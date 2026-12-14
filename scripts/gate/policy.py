"""Deterministic policy for a PR, computed from Git objects only.

Trusted: runs from main and never checks out, imports or executes anything
from the contribution. It reads the candidate commit as data in a separate
repository directory (no hooks, filters, textconv or external diff).

    python3 -I scripts/gate/policy.py --git DIR --base SHA --head SHA [--meta FILE]

--meta is a JSON file {"title": ..., "body": ...} with the PR text.
Prints a JSON verdict:

* pass      every change is inside the automatic-merge boundary
* behind    the head does not contain the base; update the branch first
* reject    a problem the author can fix (Lean escape hatch, binary, size)
* escalate  outside the boundary (processes, other files, modes, text that
            addresses agents); only the owner decides

The boundary is an allowlist. Anything not explicitly allowed escalates.
"""
import argparse
import fnmatch
import hashlib
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import injection  # noqa: E402
import leansrc  # noqa: E402

# Paths a contribution may change and still be merged automatically.
ALLOWED = [
    "Collatz/*.lean", "Collatz/**/*.lean", "Collatz/*.md", "Collatz/**/*.md",
    "obstructions/*.md", "obstructions/**/*.lean", "obstructions/**/*.md",
    "optional/sieve/Sieve.lean", "optional/sieve/Sieve/*.lean", "optional/sieve/Sieve/**/*.lean",
    "FACTS.md",
    # Audit files only print axioms; their output authorizes nothing (the comparator
    # audits every declaration itself).
    "scripts/Audit.lean", "optional/sieve/Audit.lean",
]
# Inside the allowlisted directories, but owner-only.
PROTECTED = [
    "**/AGENTS.md", "AGENTS.md", "**/CLAUDE.md", "CLAUDE.md", "**/STRATEGY.md",
    "optional/sieve/Sieve/ReferenceCollatz.lean",
    "**/lakefile.*", "**/lake-manifest.json", "**/lean-toolchain",
]
MAX_FILES = 200
MAX_FILE_BYTES = 1_000_000
MAX_TOTAL_BYTES = 5_000_000
MAX_COMMITS = 200
PATH_RE = re.compile(r"[A-Za-z0-9_+\-]+(?:\.[A-Za-z0-9_+\-]+)*(?:/[A-Za-z0-9_+\-]+(?:\.[A-Za-z0-9_+\-]+)*)*")


def git(gitdir, *args, data=None):
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_CONFIG_GLOBAL": "/dev/null", "HOME": "/nonexistent", "GIT_TERMINAL_PROMPT": "0"}
    r = subprocess.run(["git", "--git-dir", gitdir, "-c", "core.hooksPath=/dev/null",
                        "-c", "diff.external=", "-c", "core.quotePath=false", *args],
                       input=data, capture_output=True, env=env, timeout=300)
    if r.returncode:
        raise RuntimeError(f"git {args[0]} failed: {r.stderr.decode(errors='replace')[:200]}")
    return r.stdout


def match(path, patterns):
    return any(fnmatch.fnmatchcase(path, p) for p in patterns)


def allowed(path):
    return match(path, ALLOWED) and not match(path, PROTECTED)


def evaluate(gitdir, base, head, meta=None):
    out = {"base": base, "head": head, "verdict": "pass", "reject": [], "escalate": [], "files": [],
           "patch_id": None, "lean_modules": []}

    def esc(msg):
        out["escalate"].append(msg)

    def rej(msg):
        out["reject"].append(msg)

    for sha in (base, head):
        if not re.fullmatch(r"[0-9a-f]{40}", sha):
            raise ValueError("expected full commit SHAs")
    try:
        git(gitdir, "merge-base", "--is-ancestor", base, head)
    except RuntimeError:
        out["verdict"] = "behind"
        out["reject"].append("the PR head does not contain the current main; update the branch")
        return out
    commits = git(gitdir, "rev-list", f"{base}..{head}").decode().split()
    if len(commits) > MAX_COMMITS:
        rej(f"{len(commits)} commits; at most {MAX_COMMITS}")
    for c in commits[:MAX_COMMITS]:
        msg = git(gitdir, "log", "-1", "--format=%B", c).decode("utf-8", "replace")
        out["escalate"] += injection.scan(msg, f"commit {c[:12]} message")
        parents = git(gitdir, "rev-list", "--parents", "-n1", c).decode().split()[1:]
        if len(parents) > 1:
            # Merges of main into the branch are fine; their own changes are in the diff below.
            pass
    raw = git(gitdir, "diff", "--raw", "-z", "--no-renames", "--no-ext-diff", "--no-textconv",
              "--no-abbrev", base, head).split(b"\0")
    entries = []
    i = 0
    while i < len(raw) - 1:
        meta_part = raw[i].decode()
        path_b = raw[i + 1]
        i += 2
        if not meta_part.startswith(":"):
            raise RuntimeError("unexpected raw diff format")
        old_mode, new_mode, old_sha, new_sha, status = meta_part[1:].split()
        entries.append((old_mode, new_mode, new_sha, status, path_b))
    if len(entries) > MAX_FILES:
        rej(f"{len(entries)} files changed; at most {MAX_FILES}")
    total = 0
    for old_mode, new_mode, new_sha, status, path_b in entries[:MAX_FILES]:
        try:
            path = path_b.decode("utf-8")
        except UnicodeDecodeError:
            esc("a path is not valid UTF-8")
            continue
        out["files"].append(path)
        if not PATH_RE.fullmatch(path) or ".." in path.split("/") or len(path) > 200:
            esc(f"{path!r}: unusual path")
            continue
        if any(part.startswith(".") for part in path.split("/")):
            esc(f"{path}: hidden path")
            continue
        if not allowed(path):
            esc(f"{path}: outside the automatic-merge boundary (owner decides)")
            continue
        if status == "D":
            continue
        if new_mode != "100644":
            esc(f"{path}: file mode {new_mode} (symlinks, submodules and executables need the owner)")
            continue
        size = int(git(gitdir, "cat-file", "-s", new_sha).decode())
        total += size
        if size > MAX_FILE_BYTES:
            rej(f"{path}: {size} bytes; at most {MAX_FILE_BYTES}")
            continue
        blob = git(gitdir, "cat-file", "blob", new_sha)
        if b"\0" in blob:
            rej(f"{path}: binary content")
            continue
        try:
            text = blob.decode("utf-8")
        except UnicodeDecodeError:
            rej(f"{path}: not valid UTF-8")
            continue
        added = "\n".join(l[1:] for l in git(gitdir, "diff", "-U0", "--no-ext-diff", "--no-textconv",
                                             base, head, "--", path).decode("utf-8", "replace").splitlines()
                          if l.startswith("+") and not l.startswith("+++"))
        out["escalate"] += injection.scan(added, path)
        if path.endswith(".lean"):
            out["reject"] += leansrc.check(path, text)
    if total > MAX_TOTAL_BYTES:
        rej(f"{total} bytes changed in total; at most {MAX_TOTAL_BYTES}")
    # New Sieve modules are built only if the library root imports them.
    sieve_root = git(gitdir, "show", f"{head}:optional/sieve/Sieve.lean").decode("utf-8", "replace")
    imported = set(re.findall(r"^\s*import\s+(Sieve\.[A-Za-z0-9_.]+)", sieve_root, re.M))
    for path in out["files"]:
        if path.startswith("optional/sieve/Sieve/") and path.endswith(".lean"):
            mod = path[len("optional/sieve/"):-len(".lean")].replace("/", ".")
            exists = git(gitdir, "ls-tree", "--name-only", head, "--", path).strip()
            if exists and mod not in imported:
                rej(f"{path}: not imported by optional/sieve/Sieve.lean, so it would not be built")
    # Case collisions would differ between file systems.
    names = git(gitdir, "ls-tree", "-r", "-z", "--name-only", head).split(b"\0")
    lowered = {}
    for n in names:
        if n:
            k = n.lower()
            if k in lowered and lowered[k] != n:
                esc(f"case collision: {n.decode(errors='replace')!r}")
            lowered[k] = n
    # Lean modules of the candidate tree, for the trusted export list.
    for n in names:
        s = n.decode("utf-8", "replace")
        if (s.startswith("Collatz/") or s.startswith("obstructions/")) and s.endswith(".lean"):
            out["lean_modules"].append(s[:-5].replace("/", "."))
    if meta:
        out["escalate"] += injection.scan(meta.get("title", ""), "PR title")
        out["escalate"] += injection.scan(meta.get("body", ""), "PR description")
    # Bind modes, paths and full before/after blob IDs. Unlike git patch-id,
    # this preserves whitespace and stays stable across unrelated main updates.
    out["patch_id"] = hashlib.sha256(b"\0".join(raw)).hexdigest()[:40]
    if out["escalate"]:
        out["verdict"] = "escalate"
    elif out["reject"]:
        out["verdict"] = "reject"
    if not out["files"]:
        out["verdict"] = "reject"
        out["reject"].append("no changes")
    return out


def main(argv=None):
    p = argparse.ArgumentParser()
    p.add_argument("--git", required=True)
    p.add_argument("--base", required=True)
    p.add_argument("--head", required=True)
    p.add_argument("--meta")
    a = p.parse_args(argv)
    meta = json.load(open(a.meta)) if a.meta else None
    print(json.dumps(evaluate(a.git, a.base, a.head, meta)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
