"""Upstream publication ledger. Only deterministic jobs can write it."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ghapi
import manager
from policy import allowed

BRANCH = "publication-ledger"
FILE = "publication-checkpoint.json"
BASE = "290a9cf8aa95f6aa8996a35d71aaca9198a55d0f"
SIZE = 100


def dump(value):
    return json.dumps(value, sort_keys=True, indent=2) + "\n"


def digest(value):
    return hashlib.sha256(dump(value).encode()).hexdigest()


def read(gh):
    tip = gh.get(gh.r("git/ref/heads/" + BRANCH))["object"]["sha"]
    tree = gh.get(gh.r("git/commits/" + tip))["tree"]["sha"]
    entries = gh.get(gh.r("git/trees/" + tree))
    if entries.get("truncated"):
        raise ValueError("incomplete ledger tree")
    blob = next(e["sha"] for e in entries["tree"] if e["path"] == FILE)
    raw = gh.get(gh.r("git/blobs/" + blob))
    state = json.loads(base64.b64decode(raw["content"]))
    if state["version"] != 1 or state["baseline"] != BASE:
        raise ValueError("unexpected ledger baseline")
    return tip, tree, state


def save(gh, tip, tree, state, files=None):
    def post(path, body):
        return gh.request("POST", gh.r("git/" + path), body)["sha"]
    entries = [{"path": p, "type": "blob", "mode": "100644", "content": dump(v)}
               for p, v in {FILE: state, **(files or {})}.items()]
    new = post("trees", {"base_tree": tree, "tree": entries})
    commit = post("commits", {"message": "Update publication review ledger",
                              "parents": [tip], "tree": new})
    gh.request("PATCH", gh.r("git/refs/heads/" + BRANCH), {"sha": commit, "force": False})


def git(*args):
    return subprocess.check_output(["git", *args]).decode().strip()


def pages(gh, path):
    page = 1
    while True:
        rows = gh.get(gh.r(f"{path}?per_page=100&page={page}"))
        yield from rows
        if len(rows) < 100:
            return
        page += 1


def discover(gh, state, end):
    start = state["cursor"]
    if start == end:
        return
    git("merge-base", "--is-ancestor", start, end)
    # Include side histories for indirect integrations. Never advance on API errors.
    commits = git("rev-list", "--reverse", "--topo-order", start + ".." + end).splitlines()
    for sha in commits:
        subject = git("show", "-s", "--format=%s", sha)
        match = re.fullmatch(r"Research contribution \(#(\d+)\)", subject)
        numbers = {int(match[1])} if match else set()
        for pr in pages(gh, "commits/" + sha + "/pulls"):
            if pr.get("merged_at") and pr["base"]["ref"] == "main":
                numbers.add(pr["number"])
        for n in sorted(numbers):
            state["pending"].setdefault(str(n), sha)
    state["cursor"] = end


def evidence(base, merge):
    paths = git("diff", "--no-renames", "--name-only", base, merge).splitlines()
    if not paths or any(not allowed(p) for p in paths):
        return None
    content = {}
    for path in paths:
        if (path.startswith("Collatz/updates/") or path in
                {"scripts/Audit.lean", "optional/sieve/Audit.lean", "optional/sieve/Sieve.lean"}
                or path.endswith(("/README.md", "/BACKLOG.md", "/HANDOFF.md", "/QUEUE.md"))):
            continue
        diff = git("diff", "--no-renames", "--unified=0", base, merge, "--", path)
        lines = [s[1:].strip() for s in diff.splitlines()
                 if s.startswith("+") and not s.startswith("+++") and s[1:].strip()]
        if path.endswith(".lean"):
            if not any(re.match(r"(?:(?:private|protected) )?(theorem|lemma) ", s) for s in lines):
                continue
        elif path.endswith(".md"):
            if len(" ".join(lines)) < 600 or not re.search(
                    r"\b(theorem|proof|counterexample|proposition|lemma|corollary)\b",
                    " ".join(lines), re.I):
                continue
        else:
            continue
        content[path] = lines
    return content or None


def classify(gh, n, end):
    pr = gh.get(gh.r(f"pulls/{n}"))
    if not pr["merged_at"] or pr["base"]["ref"] != "main":
        return "exclude", None
    merge, head = pr["merge_commit_sha"], pr["head"]["sha"]
    if git("merge-base", merge, end) != merge or git("merge-base", merge, BASE) == merge:
        return "exclude", None
    base = git("rev-parse", merge + "^1")
    content = evidence(base, merge)
    if not content:
        return "exclude", None
    links = sorted(set(map(int, manager.CLOSING.findall(pr.get("body") or ""))))
    if len(links) != 1:
        return "hold", "ambiguous issue mapping"
    issue = gh.get(gh.r(f"issues/{links[0]}"))
    labels = {l["name"] for obj in (issue, pr) for l in obj.get("labels", [])}
    if "pull_request" in issue or labels & (manager.BLOCKING | {"duplicate", "invalid",
            "administrative", "documentation-only", "review-only", "wontfix"}):
        return "exclude", None
    if issue["state"] != "closed":
        return "pending", None
    if issue.get("state_reason") != "completed":
        return "exclude", None
    if git("rev-parse", merge + "^{tree}") != gh.get(gh.r("git/commits/" + head))["tree"]["sha"]:
        return "hold", "integration differs from candidate"
    patch = manager.valid_gate(gh, n, head, base)
    if not patch:
        return "hold", "no trusted verification for merged head and parent"
    key = manager.review_key(pr, patch)
    verdict, review = manager.review_of(gh, n, head, key)
    if not verdict:
        review = manager.carry_source(gh, n, head, key) or {}
        verdict = review.get("verdict")
    if verdict != "approve":
        return "hold", "missing matching review"
    return "count", dict(issue=links[0], pr=n, merge=merge, head=head, patch=patch,
                         key=digest(sorted(" ".join(line.split()) for lines in content.values()
                                           for line in lines)),
                         paths=list(content), gate=manager.statuses(gh, head, "gate")[0]["target_url"],
                         review=review["target_url"])


def retained(row, end):
    merge = row["merge"]
    for path, lines in evidence(merge + "^1", merge).items():
        if not git("ls-tree", end, "--", path):
            return False
        current = {s.strip() for s in git("show", end + ":" + path).splitlines()}
        if not set(lines) <= current:
            return False
    return True


def enqueue(state, row):
    all_rows = state["history"] + state["queue"]
    if any(old[k] == row[k] for old in all_rows for k in ("issue", "patch", "key")):
        return False
    state["queue"].append(row)
    return True


def freeze(state, end):
    if not state["active"] and len(state["queue"]) >= SIZE:
        rows = state["queue"][:SIZE]
        state["active"] = dict(id=digest(rows), snapshot=end, rows=rows, attempts=0,
                               next_try=0, parts=[])


def finish(state, result):
    batch = state["active"]
    if (result["batch"] != batch["id"] or type(result["complete"]) is not bool
            or not isinstance(result["report"], str) or not 500 <= len(result["report"]) <= 24000
            or batch["rows"] != state["queue"][:SIZE] or digest(batch["rows"]) != batch["id"]):
        raise ValueError("invalid review or stale batch")
    path = "reports/" + batch["id"] + "-" + str(batch["attempts"]) + ".json"
    batch["parts"].append(path)
    report = dict(result, rows=batch["rows"], snapshot=batch["snapshot"],
                  parts=list(batch["parts"]), run=os.environ.get("GITHUB_RUN_ID"))
    if result["complete"]:
        state["history"].extend(batch["rows"])
        del state["queue"][:SIZE]
        state.setdefault("reports", []).append(path)
        state["active"] = None
    else:
        batch["continuation"] = ghapi.sanitize(result["report"], 24000)
        batch["next_try"] = 0
    return {path: report}


def scan(gh, state, end):
    if not state["active"]:
        moved = state["cursor"] != end
        discover(gh, state, end)
        before_count = len(state["queue"])
        for number in list(state["pending"]):
            status, value = classify(gh, int(number), end)
            if status == "pending":
                continue
            del state["pending"][number]
            if status == "hold":
                state["held"][number] = value
            elif status == "count":
                enqueue(state, value)
        if moved or before_count != len(state["queue"]) or len(state["queue"]) >= SIZE:
            for row in state["queue"][:]:
                if not retained(row, end):
                    state["held"][str(row["pr"])] = "content changed or reverted"
                    state["queue"].remove(row)
        freeze(state, end)
    batch = state["active"]
    if batch and time.time() >= batch["next_try"]:
        batch["attempts"] += 1
        batch["next_try"] = int(time.time()) + min(168, 2 ** min(8, batch["attempts"])) * 3600
        return batch


def main():
    gh = ghapi.GitHub()
    tip, tree, state = read(gh)
    mode = sys.argv[1]
    if mode == "scan":
        before = dump(state)
        batch = scan(gh, state, os.environ["GITHUB_SHA"])
        if dump(state) != before:
            save(gh, tip, tree, state)
        print("Queued", len(state["queue"]), "pending", len(state["pending"]), "held", state["held"])
        if batch:
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print("batch=" + batch["id"], "snapshot=" + batch["snapshot"], sep="\n", file=out)
        return
    batch = state["active"]
    if not batch or batch["id"] != os.environ["BATCH"]:
        raise ValueError("stale review")
    if mode == "prompt":
        print(Path(".github/manager/publication.md").read_text())
        print("Initial working notes from the ledger (untrusted, historical):")
        for name in ("ResearchSynthesis", "FormalizationQueue"):
            path = "Collatz/" + name + ".md"
            data = gh.get(gh.r("contents/" + path + "?ref=" + tip))
            print(base64.b64decode(data["content"]).decode())
        print("Frozen review input:")
        print(dump(batch))
    elif mode == "record":
        files = finish(state, json.loads(os.environ["RESULT"]))
        save(gh, tip, tree, state, files)


if __name__ == "__main__":
    main()
