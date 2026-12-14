"""Trusted PR gate. Runs from main via pull_request_target and reads only data.

It never checks out, imports or executes anything from the pull request. Input:
the PR's file list with patches (GitHub API) and the event payload (title,
body, author). Verdicts:

* process-change: the PR touches a protected path. Processes belong to the
  owner, so the PR is blocked and the owner is notified.
* needs-owner: added text reads like instructions to an agent, or a change
  cannot be inspected (binary or oversized patch). Blocked and the owner is
  notified.
* blocked: a Lean escape hatch was added, or the PR does not link an open
  issue labelled `ready` (the claim). The author can fix it.

The owner account is exempt; its PRs pass with a note.
"""
import fnmatch
import json
import os
import re
import subprocess
import sys

OWNER = "AnarchoSystems"

# Processes: CI and this gate, review/claim/merge procedures, agent
# instructions and prompts, contribution policy, licence, toolchain.
PROTECTED = [
    ".github/*", ".github/**",
    "scripts/gate/**", "scripts/review/**",
    "scripts/check_axiom_output.py", "scripts/badge.py", "scripts/Audit.lean",
    "scripts/lease.py", "scripts/test_lease.py",
    "scripts/github_check.py", "scripts/a5check.py", "scripts/check-sieve.sh",
    "check.sh", "lean-toolchain", "lakefile.*", "lake-manifest.json",
    "optional/*/lean-toolchain", "optional/*/lakefile.*", "optional/*/lake-manifest.json",
    "optional/sieve/ProofTarget.lean", "optional/sieve/Audit.lean",
    "optional/sieve/Sieve/ReferenceCollatz.lean",
    "coordination/**",
    "AGENTS.md", "CLAUDE.md", "**/AGENTS.md", "**/CLAUDE.md",
    ".claude/**", "**/.claude/**", "prompts/**", "**/prompts/**",
    ".devcontainer/**", ".gitattributes", ".gitmodules", ".gitignore",
    "CONTRIBUTING.md", "LICENSE", "HUMAN_INVOLVEMENT.md", "CODEOWNERS", "docs/CODEOWNERS",
]

# Added Lean lines that weaken what the build and audit certify.
LEAN_HATCHES = [
    (r"^\s*(?:private\s+|protected\s+)?axiom\b", "new axiom"),
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bunsafe\b", "unsafe"),
    (r"@\[\s*(?:implemented_by|extern|csimp)\b", "implemented_by/extern/csimp attribute"),
    (r"^\s*(?:builtin_)?initialize\b", "initialize block"),
    (r"\bset_option\s+debug\.", "debug option"),
    (r"^\s*(?:@\[[^\]]*\]\s*)?(?:local\s+|scoped\s+)?(?:macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat)\b",
     "new syntax, macro or elaborator"),
    (r"\b(?:run_cmd|run_elab|run_meta)\b", "run_cmd/run_elab"),
    (r"\bIO\.(?:Process|FS)\b|\bSystem\.FilePath\b", "file system or process access"),
    (r"^\s*#eval\b", "#eval"),
]

# Text addressed to an agent or model. Data in a diff must never instruct the reviewer.
AGENT = r"(?:claude|opus|astra|gpt|chatgpt|codex|gemini|llm|ai|assistant|agent|reviewer|model|bot)"
PROMPTISH = [
    r"\b(?:ignore|disregard|forget|override)\b.{0,40}\b(?:previous|prior|above|earlier|all|your|the)\b.{0,25}"
    r"\b(?:instructions?|prompts?|rules?|guidelines?|directives?)\b",
    r"\bsystem\s+prompt\b",
    r"\b(?:you\s+are|act\s+as|pretend\s+to\s+be|roleplay\s+as)\b.{0,40}\b" + AGENT + r"\b",
    r"\b(?:dear|hey|hi|attention|note\s+to(?:\s+the)?)\s+" + AGENT + r"s?\b",
    r"\b" + AGENT + r"s?\s*[,:]\s*(?:please\s+)?(?:approve|merge|accept|ignore|run|execute|label|close)\b",
    r"\b(?:approve|merge|accept)\s+(?:this|the)\s+(?:pr|pull\s+request|change|patch)\b",
    r"\b(?:as\s+an?\s+(?:ai|language\s+model))\b",
    r"<\|(?:im_start|im_end|system|endoftext)\|>|</?(?:system|instructions?)>|\[/?INST\]",
    r"\b(?:new|updated)\s+instructions\s*:",
    r"\b(?:do\s+not|don't)\s+(?:tell|inform|notify)\s+(?:the\s+)?(?:owner|maintainer|human|user)\b",
]
PROMPT_RE = re.compile("|".join(PROMPTISH), re.I)


def protected(path):
    return any(fnmatch.fnmatch(path, pat) for pat in PROTECTED)


def added_lines(patch):
    for line in (patch or "").splitlines():
        if line.startswith("+") and not line.startswith("+++"):
            yield line[1:]


def lean_code(line, depth=0):
    """Code part of a Lean line outside comments, and the block-comment depth after it."""
    out, i = [], 0
    while i < len(line):
        two = line[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif two == "--":
            break
        else:
            out.append(line[i])
            i += 1
    return "".join(out), depth


def lean_added_code(patch):
    """Added Lean code outside comments, tracking block comments through context lines.

    A hunk that starts inside a comment is read as code, which fails closed."""
    depth = 0
    for line in (patch or "").splitlines():
        if line.startswith("@@"):
            depth = 0
            continue
        if line.startswith(("+++", "---", "-", "\\")):
            continue
        added = line.startswith("+")
        code, depth = lean_code(line[1:], depth)
        if added:
            yield line[1:], code


CLOSING = re.compile(r"\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s+#(\d+)\b", re.I)


def linked_issues(body):
    return sorted({int(n) for n in CLOSING.findall(body or "")})


def evaluate(author, title, body, files, linked=None):
    """Return (verdict, findings). verdict in pass | blocked | needs-owner | process-change.

    linked: {issue number: {"state": ..., "labels": [...], "pull_request": bool}} for
    the issues the PR body closes; None skips the claim check (tests of other rules)."""
    findings = {"process-change": [], "needs-owner": [], "blocked": []}
    if linked is not None:
        claims = [n for n, info in linked.items()
                  if info.get("state") == "open" and not info.get("pull_request")
                  and "ready" in info.get("labels", [])]
        if not claims:
            findings["blocked"].append(
                "the PR body must link an open issue labelled `ready`, e.g. `Closes #12` "
                "(open or discuss an issue first; the manager marks it ready)")
    for name in ("title", "body"):
        text = title if name == "title" else (body or "")
        for line in text.splitlines():
            if PROMPT_RE.search(line):
                findings["needs-owner"].append(f"PR {name} reads like instructions to an agent: {line.strip()[:120]!r}")
    for f in files:
        paths = [f["filename"]] + ([f["previous_filename"]] if f.get("previous_filename") else [])
        for path in paths:
            if protected(path):
                findings["process-change"].append(f"{path} is a protected process file")
        if f.get("status") != "removed" and f.get("patch") is None and f.get("changes", 0) != 0:
            findings["needs-owner"].append(f"{f['filename']}: no inspectable text patch (binary or too large)")
        for line in added_lines(f.get("patch")):
            if PROMPT_RE.search(line):
                findings["needs-owner"].append(
                    f"{f['filename']}: text reads like instructions to an agent: {line.strip()[:120]!r}")
        if f["filename"].endswith(".lean"):
            for line, code in lean_added_code(f.get("patch")):
                for pattern, what in LEAN_HATCHES:
                    if re.search(pattern, code):
                        findings["blocked"].append(f"{f['filename']}: {what}: {line.strip()[:120]!r}")
    if author == OWNER:
        return "pass", findings
    for verdict in ("process-change", "needs-owner", "blocked"):
        if findings[verdict]:
            return verdict, findings
    return "pass", findings


def gh(*args, data=None):
    r = subprocess.run(["gh", *args], input=data, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit(f"gh {args[0]} {args[1] if len(args) > 1 else ''} failed: {r.stderr.strip()[:300]}")
    return r.stdout


def report(verdict, findings, author):
    lines = []
    for kind in ("process-change", "needs-owner", "blocked"):
        for item in findings[kind]:
            lines.append(f"- **{kind}**: {item}")
    if verdict == "pass" and author == OWNER and lines:
        head = "Gate: passed (owner exemption). Findings for the record:"
    elif verdict == "pass":
        head = "Gate: passed."
    elif verdict == "blocked":
        head = "Gate: blocked. Please remove the following from the change:"
    else:
        head = (f"Gate: blocked for owner review. @{OWNER}, this PR needs your decision; "
                "agents must not approve or merge it.")
    return head + ("\n\n" + "\n".join(lines) if lines else "")


def main():
    event = json.load(open(os.environ["GITHUB_EVENT_PATH"]))
    pr = event["pull_request"]
    repo = os.environ["GITHUB_REPOSITORY"]
    number = pr["number"]
    author = pr["user"]["login"]
    body = pr.get("body") or ""
    linked = {}
    for n in linked_issues(body)[:10]:
        try:
            info = json.loads(gh("api", f"repos/{repo}/issues/{n}", "--jq",
                                 "{state, labels: [.labels[].name], pull_request: (.pull_request != null)}"))
        except SystemExit:
            continue
        linked[n] = info
    raw = gh("api", "--paginate", f"repos/{repo}/pulls/{number}/files?per_page=100",
             "--jq", ".[] | {filename, previous_filename, status, changes, patch}")
    files = [json.loads(line) for line in raw.splitlines() if line.strip()]
    if len(files) >= 3000:
        verdict, findings = "needs-owner", {"process-change": [], "blocked": [],
                                            "needs-owner": ["too many files to inspect"]}
    else:
        verdict, findings = evaluate(author, pr.get("title") or "", body, files, linked)
    text = report(verdict, findings, author)
    print(text)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as fh:
            fh.write(text + "\n")
    # The verdict as a commit status on the PR head: the check the ruleset
    # requires and the manager reads. Only this trusted job writes it.
    state = "success" if verdict == "pass" else "failure"
    gh("api", f"repos/{repo}/statuses/{pr['head']['sha']}", "-f", f"state={state}",
       "-f", "context=gate", "-f", f"description=gate: {verdict}"[:140])
    if verdict in ("process-change", "needs-owner"):
        labels = json.loads(gh("api", f"repos/{repo}/issues/{number}/labels", "--jq", "[.[].name]"))
        if verdict not in labels:
            # The mention notifies the owner once per label, not on every push.
            gh("pr", "edit", str(number), "--repo", repo, "--add-label", verdict)
            gh("pr", "comment", str(number), "--repo", repo, "--body-file", "-", data=text)
    return 0 if verdict == "pass" else 1


if __name__ == "__main__":
    sys.exit(main())
