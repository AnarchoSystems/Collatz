"""Deterministic side of the manager. Claude only reads and comments; this script decides.

Subcommands (run from main in the manager workflows, with GH_TOKEN):
  ready [--sha SHA]       print JSON [{number, sha}] of PRs ready for review
  verdict NUMBER SHA      act on the manager's review comment for that commit
  issue-ok NUMBER         exit 0 if the manager may comment on this issue now
  labels NUMBER SINCE     apply the labels from the manager's latest triage comment

A review comment ends with   <!-- manager-review sha=<40 hex> verdict=APPROVE|CHANGES|ESCALATE -->
A triage comment ends with   <!-- manager-triage labels=a,b,c -->
Only comments by github-actions[bot] count; anyone else writing a marker is ignored.
"""
import datetime as dt
import json
import os
import re
import subprocess
import sys

OWNER = "AnarchoSystems"
BOT = "github-actions[bot]"
REPO = os.environ.get("GITHUB_REPOSITORY", "AnarchoSystems/Collatz")
CI_CHECKS = {"Std build and audit", "Optional Mathlib sieve check", "Process tooling tests"}
BLOCKING = {"hold", "needs-owner", "process-change", "needs-astra"}
LABELS = {"proposed", "ready", "tier:frontier", "tier:standard", "process-change",
          "needs-owner", "needs-astra", "question", "duplicate", "bug"}
MAX_REVIEWS = 3
DAILY_ISSUE_COMMENTS = 8
REVIEW = re.compile(r"<!--\s*manager-review\s+sha=([0-9a-f]{40})\s+verdict=(APPROVE|CHANGES|ESCALATE)\s*-->")
TRIAGE = re.compile(r"<!--\s*manager-triage\s+labels=([a-z0-9:,\- ]*)\s*-->")


def gh(*args, data=None, check=True):
    r = subprocess.run(["gh", *args], input=data, capture_output=True, text=True)
    if check and r.returncode:
        raise SystemExit(f"gh {' '.join(args[:2])} failed: {r.stderr.strip()[:300]}")
    return r.stdout


def api(path, *extra):
    return json.loads(gh("api", path, *extra) or "null")


def paged(path):
    out = gh("api", "--paginate", path, "--jq", ".[]")
    return [json.loads(line) for line in out.splitlines() if line.strip()]


def bot_comments(number):
    return [c for c in paged(f"repos/{REPO}/issues/{number}/comments?per_page=100")
            if c["user"]["login"] == BOT]


def gate_ok(sha):
    status = api(f"repos/{REPO}/commits/{sha}/status")
    states = [s["state"] for s in status.get("statuses", []) if s["context"] == "gate"]
    return bool(states) and states[0] == "success"   # newest first


def ci_ok(sha):
    runs = api(f"repos/{REPO}/commits/{sha}/check-runs?per_page=100")["check_runs"]
    latest = {}
    for run in sorted(runs, key=lambda r: r.get("started_at") or ""):
        latest[run["name"]] = run
    return all(name in latest and latest[name]["conclusion"] == "success" for name in CI_CHECKS)


def reviewed(number, sha):
    return any(m.group(1) == sha for c in bot_comments(number) for m in REVIEW.finditer(c["body"] or ""))


def ready(sha=None):
    prs = paged(f"repos/{REPO}/pulls?state=open&per_page=100")
    out = []
    for pr in prs:
        head = pr["head"]["sha"]
        if sha and head != sha:
            continue
        if pr["draft"] or {l["name"] for l in pr["labels"]} & BLOCKING:
            continue
        if gate_ok(head) and ci_ok(head) and not reviewed(pr["number"], head):
            out.append({"number": pr["number"], "sha": head})
        if len(out) >= MAX_REVIEWS:
            break
    return out


def verdict(number, sha):
    pr = api(f"repos/{REPO}/pulls/{number}")
    found = [m.group(2) for c in bot_comments(number) for m in REVIEW.finditer(c["body"] or "")
             if m.group(1) == sha]
    if not found:
        print(f"#{number}: no manager verdict for {sha[:12]}; nothing to do")
        return 0
    v = found[-1]
    labels = {l["name"] for l in pr["labels"]}
    if v == "ESCALATE":
        gh("pr", "edit", str(number), "--repo", REPO, "--add-label", "needs-astra")
        print(f"#{number}: escalated to Astra")
    elif v == "CHANGES":
        gh("pr", "edit", str(number), "--repo", REPO, "--add-label", "changes-requested")
        print(f"#{number}: changes requested")
    elif pr["state"] != "open" or pr["draft"] or pr["head"]["sha"] != sha or labels & BLOCKING:
        print(f"#{number}: approved, but the PR changed or is on hold; not merging")
    elif not (gate_ok(sha) and ci_ok(sha)):
        print(f"#{number}: approved, but checks are no longer green; not merging")
    else:
        # --match-head-commit: merge exactly the reviewed commit or nothing.
        gh("pr", "merge", str(number), "--repo", REPO, "--squash", "--match-head-commit", sha)
        print(f"#{number}: merged {sha[:12]}")
        # Pushes made with the workflow token start no workflows; start them explicitly.
        for wf in ("ci.yml", "badges.yml"):
            gh("workflow", "run", wf, "--repo", REPO, "--ref", "main", check=False)
    return 0


def issue_ok(number):
    since = dt.datetime.now(dt.timezone.utc) - dt.timedelta(days=1)
    recent = [c for c in bot_comments(number)
              if dt.datetime.fromisoformat(c["created_at"].replace("Z", "+00:00")) > since]
    if len(recent) >= DAILY_ISSUE_COMMENTS:
        print(f"#{number}: daily manager comment cap reached")
        return 1
    return 0


def labels(number, since):
    since_t = dt.datetime.fromisoformat(since.replace("Z", "+00:00"))
    marks = [m.group(1) for c in bot_comments(number)
             if dt.datetime.fromisoformat(c["created_at"].replace("Z", "+00:00")) >= since_t
             for m in TRIAGE.finditer(c["body"] or "")]
    if not marks:
        print(f"#{number}: no triage marker")
        return 0
    want = {x.strip() for x in marks[-1].split(",") if x.strip()} & LABELS
    issue = api(f"repos/{REPO}/issues/{number}")
    have = {l["name"] for l in issue["labels"]}
    if "ready" in want:
        want.discard("proposed")
    remove = {"proposed"} & have if "ready" in want else set()
    args = []
    for l in sorted(want - have):
        args += ["--add-label", l]
    for l in sorted(remove):
        args += ["--remove-label", l]
    kind = "pr" if issue.get("pull_request") else "issue"
    if args:
        gh(kind, "edit", str(number), "--repo", REPO, *args)
    if {"process-change", "needs-owner"} & (want - have):
        gh(kind, "comment", str(number), "--repo", REPO, "--body",
           f"@{OWNER}: the manager flagged this for your decision "
           f"({', '.join(sorted({'process-change', 'needs-owner'} & want))}).")
    print(f"#{number}: labels {sorted(want)}")
    return 0


def main(argv):
    if not argv:
        raise SystemExit(__doc__)
    cmd, rest = argv[0], argv[1:]
    if cmd == "ready":
        sha = rest[rest.index("--sha") + 1] if "--sha" in rest else None
        print(json.dumps(ready(sha)))
        return 0
    if cmd == "verdict":
        return verdict(int(rest[0]), rest[1])
    if cmd == "issue-ok":
        return issue_ok(int(rest[0]))
    if cmd == "labels":
        return labels(int(rest[0]), rest[1])
    raise SystemExit(f"unknown command {cmd}")


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
