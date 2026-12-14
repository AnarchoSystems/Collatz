"""Deterministic side of the manager. The model only returns a verdict; this decides.

Security model (coordination/SECURITY.md): the manager model may be
prompt-injected and make arbitrarily bad judgements. It has no tools and no
credentials; its structured verdict is checked against a schema and bound to
this invocation (PR, patch-id, nonce). Merging is authorized here, from
GitHub state re-read immediately before the merge.

Subcommands (run from main, GH_TOKEN and GITHUB_REPOSITORY in the env):
  plan                         JSON plan for one scheduler run
  kick PLAN_JSON               dispatch verification, update branches, carry reviews
  prepare-review N HEAD DIR    write the review prompt for PR N at HEAD to DIR/prompt.md
  record-review N HEAD PATCH NONCE   validate $OUTPUT and post the manager-review status
  merge N HEAD                 revalidate everything and merge (if MANAGER_AUTOMERGE=true)
  issue-cap N AUTHOR           exit 0 if the issue manager may run now
  prepare-issue N DIR          write the issue prompt to DIR/prompt.md
  record-issue N NONCE         validate $OUTPUT, post the comment, apply allowed labels
"""
import datetime as dt
import hashlib
import json
import os
import re
import secrets
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ghapi  # noqa: E402
import retry  # noqa: E402
import strikes  # noqa: E402
from ghapi import BOT, OWNER, sanitize  # noqa: E402

HEX = re.compile(r"[0-9a-f]{40}")
BLOCKING = {"hold", "needs-owner", "process-change", "needs-astra", "changes-requested"}
ISSUE_BLOCKING = {"hold", "needs-owner", "process-change"}
ISSUE_LABELS = {"proposed", "ready", "tier:frontier", "tier:standard", "process-change",
                "needs-owner", "question", "duplicate", "bug"}
CLOSING = re.compile(r"(?i)\b(?:close[sd]?|fix(?:e[sd])?|resolve[sd]?)\s*:?\s+#([1-9][0-9]{0,9})\b")
GATE_DESC = re.compile(r"^ok patch=([0-9a-f]{40}) base=([0-9a-f]{40})$")
REVIEW_DESC = re.compile(r"^(approve|changes|escalate) patch=([0-9a-f]{40})$")
VERIFY_WF = ".github/workflows/verify.yml"
REVIEW_WF = ".github/workflows/manager-review.yml"
# Resource limits, repository-wide.
MAX_OPEN_PRS = 50
MAX_VERIFY_PER_PR_DAY = 8
MAX_VERIFY_DAY = 300
MAX_MERGES_DAY = 5000
MAX_AUTHOR_MERGES = 100
MAX_UPDATES_PER_PR_DAY = 3
MAX_DIFF_REVIEW = 45_000
CONTEXT_FILES = ["AGENTS.md", "README.md", "Collatz/STRATEGY.md", "obstructions/README.md",
                 "obstructions/LITERATURE.md", "CONTRIBUTING.md"]


def now():
    return dt.datetime.now(dt.timezone.utc)


def ts(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def day_ago():
    return now() - dt.timedelta(days=1)


# ---------------------------------------------------------------- GitHub state

def main_sha(gh):
    return gh.get(gh.r("branches/main"))["commit"]["sha"]


def contains(gh, head, base):
    """True if head contains base (the PR is up to date with main)."""
    c = gh.get(gh.r(f"compare/{base}...{head}"))
    return c["status"] in ("ahead", "identical") and c["behind_by"] == 0


def statuses(gh, sha, context):
    """Statuses for one context, newest first, created by the workflow bot only."""
    out = []
    for s in gh.paged(gh.r(f"commits/{sha}/statuses"), limit=300):
        if s.get("context") == context and (s.get("creator") or {}).get("login") == BOT:
            out.append(s)
    return out


def run_of(gh, url):
    m = re.fullmatch(rf"https://github\.com/{re.escape(gh.repo)}/actions/runs/(\d+)(?:/.*)?", url or "")
    if not m:
        return None
    return gh.get(gh.r(f"actions/runs/{m.group(1)}"))


def valid_gate(gh, pr, head, base):
    """The newest `gate` status on head, if it is a success posted by a verify run
    dispatched from main for exactly (pr, head, base). Returns the patch-id or None."""
    st = statuses(gh, head, "gate")
    if not st or st[0]["state"] != "success":
        return None
    m = GATE_DESC.fullmatch(st[0].get("description") or "")
    if not m or m.group(2) != base:
        return None
    run = run_of(gh, st[0].get("target_url"))
    if not run or run.get("path") != VERIFY_WF or run.get("event") != "workflow_dispatch" \
            or run.get("head_branch") != "main" or run["repository"]["full_name"] != gh.repo \
            or run.get("status") != "completed" or run.get("conclusion") != "success" \
            or run.get("head_sha") != base \
            or run.get("display_title") != f"verify pr={pr} head={head} base={base}":
        return None
    return m.group(1)


def review_key(pr, patch):
    # Reuse a review only for identical PR text, issue links and file changes.
    data = json.dumps([pr["number"], pr["title"], pr.get("body") or "", patch])
    return hashlib.sha256(data.encode()).hexdigest()[:40]


def review_of(gh, n, head, patch):
    """The newest manager-review verdict for patch on head, posted by a manager run on main."""
    for s in statuses(gh, head, "manager-review"):
        m = REVIEW_DESC.fullmatch(s.get("description") or "")
        if not m or m.group(2) != patch:
            continue
        run = run_of(gh, s.get("target_url"))
        if not run or run.get("path") != REVIEW_WF or run.get("event") != "workflow_dispatch" \
                or run.get("head_branch") != "main" or run["repository"]["full_name"] != gh.repo \
                or run.get("status") != "completed" or run.get("conclusion") != "success" \
                or run.get("display_title") != f"manager review #{n} head={head}" \
                or s.get("state") != ("success" if m.group(1) == "approve" else "failure"):
            continue
        return m.group(1), s
    return None, None


def linked_issue_ok(gh, pr, completion=None):
    nums = sorted({int(n) for n in CLOSING.findall(pr.get("body") or "")})
    if len(nums) > 3:
        return False, "at most three linked issues"
    if not nums:
        return False, "no linked issue (`Closes #n`)"
    # Only explicit leading lines request completion. Incidental references
    # elsewhere still require authorization, as before.
    requested = set()
    if completion is not None:
        for line in (pr.get("body") or "").strip().splitlines():
            match = CLOSING.fullmatch(line.strip())
            if not match:
                break
            requested.add(int(match.group(1)))
    for n in nums:
        try:
            issue = gh.get(gh.r(f"issues/{n}"))
        except ghapi.APIError:
            return False, f"#{n} not found"
        labels = {l["name"] for l in issue.get("labels", [])}
        if "pull_request" in issue or issue.get("state") != "open" or "ready" not in labels \
                or labels & ISSUE_BLOCKING:
            return False, f"#{n} is not an open issue labelled ready"
        if n in requested:
            version = completion_version(issue, n)
            if version is not None:
                completion[n] = version
    return True, ""


def completion_version(issue, n):
    labels = {l["name"] for l in issue.get("labels", [])}
    if ("pull_request" in issue or issue.get("number") != n or issue.get("state") != "open"
            or issue.get("locked") is not False or "ready" not in labels
            or labels & (ISSUE_BLOCKING | {"security", "keep-open", "triage-retry"})
            or not issue.get("id") or not issue.get("updated_at")):
        return None
    return issue["id"], issue["updated_at"]


def complete_issues(gh, completion):
    """Only use targets captured by final authorization. Never parse a PR after merge."""
    failed = False
    for n, version in completion.items():
        path = gh.r(f"issues/{n}")
        try:
            issue = gh.get(path)
            if issue.get("state") == "closed":
                continue
            if completion_version(issue, n) != version:
                print(f"::warning::Issue #{n} changed during merge. Left untouched.")
                continue
            result = gh.request("PATCH", path, {"state": "closed", "state_reason": "completed"})
            if (isinstance(result, dict) and result.get("id") == version[0]
                    and result.get("state") == "closed" and result.get("state_reason") == "completed"):
                continue
        except (ghapi.APIError, OSError, ValueError):
            pass
        print(f"::error::Merge succeeded but completion of issue #{n} was not confirmed.")
        failed = True
    return failed


def runs(gh, workflow, since):
    out = []
    for r in gh.paged(gh.r(f"actions/workflows/{workflow}/runs?created=%3E%3D{since.strftime('%Y-%m-%dT%H:%M:%SZ')}"),
                      limit=500):
        out.append(r)
    return out


def merges_today(gh):
    # Direct maintenance commits and commits inside a PR are not merges.
    since = day_ago()
    counts = {}
    total = 0
    for page in range(1, 101):
        batch = gh.get(gh.r("pulls?state=closed&base=main&sort=updated&direction=desc"
                            f"&per_page=100&page={page}"))
        for pr in batch:
            if pr["merged_at"] is not None and ts(pr["merged_at"]) >= since:
                key = pr["user"]["login"].casefold()
                counts[key] = counts.get(key, 0) + 1
                total += 1
        if total >= MAX_MERGES_DAY or len(batch) < 100 or ts(batch[-1]["updated_at"]) < since:
            return total, counts
    return MAX_MERGES_DAY, counts  # incomplete window


def at_limit(usage, pr):
    total, counts = usage
    return total >= MAX_MERGES_DAY or counts.get(pr["user"]["login"].casefold(), 0) >= MAX_AUTHOR_MERGES


# ---------------------------------------------------------------- planning

def incomplete(status):
    return status["state"] == "error" or status.get("description") in {
        "the build did not complete", "the trusted check did not complete",
        "the inventory did not complete", "policy check did not complete"}


def plan(gh):
    base = main_sha(gh)
    since = day_ago()
    vruns = runs(gh, "verify.yml", since)
    mruns = [s for s in vruns if s.get("event") == "workflow_dispatch"]
    out = {"base": base, "verify": [], "update": [], "carry": [], "review": None, "merge": None, "notes": []}
    pending_titles = {r.get("display_title") for r in mruns if r.get("status") != "completed"}
    prs = gh.paged(gh.r("pulls?state=open&sort=created&direction=asc"), limit=MAX_OPEN_PRS)
    usage = None
    for pr in prs:
        n, head = pr["number"], pr["head"]["sha"]
        labels = {l["name"] for l in pr.get("labels", [])}
        if pr.get("draft") or labels & BLOCKING or pr["base"]["ref"] != "main":
            continue
        if not linked_issue_ok(gh, pr)[0]:
            continue
        title = f"verify pr={n} head={head} base={base}"
        if not contains(gh, head, base):
            st = statuses(gh, head, "gate")
            if st and st[0]["state"] in ("failure", "error") and not incomplete(st[0]) and not st[0]["description"].startswith("behind"):
                continue  # recovery handles a substantive failure
            ups = [s for s in statuses(gh, head, "manager-update")
                   if ts(s["created_at"]) >= since]
            if len(ups) < MAX_UPDATES_PER_PR_DAY:
                out["update"].append({"pr": n, "head": head})
            continue
        patch = valid_gate(gh, n, head, base)
        if patch is None:
            st = statuses(gh, head, "gate")
            if st and st[0]["state"] in ("failure", "error") and st[0]["description"] != "behind main: update the branch" \
                    and GATE_DESC.fullmatch(st[0].get("description") or "") is None:
                fresh = [r for r in mruns if r.get("display_title") == title]
                if fresh and not incomplete(st[0]):
                    continue  # deterministic failure belongs to recovery
                if fresh and st[0].get("created_at") and now() < retry.due(st[0]["created_at"], len(fresh)):
                    continue
            if title in pending_titles:
                continue
            per_pr = sum(1 for r in mruns if r.get("display_title", "").startswith(f"verify pr={n} ")
                         and r.get("conclusion") != "cancelled"
                         and not (r.get("conclusion") == "success" and r.get("head_sha", base) != base))
            if per_pr < MAX_VERIFY_PER_PR_DAY and len(mruns) + len(out["verify"]) < MAX_VERIFY_DAY:
                out["verify"].append({"pr": n, "head": head, "base": base})
            else:
                out["notes"].append(f"#{n}: verification cap reached")
            continue
        patch = review_key(pr, patch)
        verdict, _ = review_of(gh, n, head, patch)
        if verdict is None:
            carried = carry_source(gh, n, head, patch)
            if carried:
                verdict = carried["verdict"]
            elif out["review"] is None:
                _, ready = retry.review_state(statuses(gh, head, "manager-retry"), patch, now())
                if ready and not strikes.blocked(gh, pr["user"]["login"], now()):
                    out["review"] = {"pr": n, "head": head, "base": base, "patch": patch}
                else:
                    out["notes"].append(f"#{n}: review deferred by cooldown")
        if verdict == "approve" and out["merge"] is None:
            if "manager-approved" in labels and os.environ.get("MANAGER_AUTOMERGE") != "true":
                continue
            if usage is None:
                usage = merges_today(gh)
            if not at_limit(usage, pr):
                out["merge"] = {"pr": n, "head": head}
    # A merge invalidates every check against this base. Avoid starting work
    # already known to be obsolete. Keep the global rolling budget intact.
    if out["merge"]:
        out["verify"] = []
        out["update"] = []
    if out["review"]:
        mr = runs(gh, "manager-review.yml", since)
        if any(r.get("status") != "completed" for r in mr):
            out["review"] = None
    queued = gh.paged(gh.r(f"issues?state=open&labels={retry.LABEL}&sort=updated&direction=asc"), limit=100)
    for it in queued:
        try:
            ready = retry.issue_due(gh, it, now())
            if ready:
                c, _, _ = retry.note(gh, it["number"])
                ready = not strikes.blocked(gh, retry.requester(c) or it["user"]["login"], now())
        except (ValueError, ghapi.APIError):
            out["notes"].append(f"#{it['number']}: could not validate retry state")
            continue
        if ready:
            out["triage"] = it["number"]
            break
    return out


def carry_source(gh, n, head, patch):
    """A commit of this PR whose valid review covers the same patch-id (main moved, the
    contribution did not): the verdict carries over without a fresh model review."""
    for c in reversed(gh.paged(gh.r(f"pulls/{n}/commits"), limit=250)):
        if c["sha"] == head:
            continue
        v, s = review_of(gh, n, c["sha"], patch)
        if v:
            return {"sha": c["sha"], "verdict": v, "target_url": s["target_url"]}
    return None


def kick(gh, p):
    for v in p["verify"]:
        gh.request("POST", gh.r(f"statuses/{v['head']}"), {
            "context": "gate", "state": "pending", "description": f"Verifying PR #{v['pr']} against {v['base'][:12]}",
            "target_url": f"https://github.com/{gh.repo}/actions/workflows/verify.yml"})
        gh.request("POST", gh.r("actions/workflows/verify.yml/dispatches"),
                   {"ref": "main", "inputs": {"pr": str(v["pr"]), "head": v["head"], "base": v["base"]}})
        print(f"#{v['pr']}: verification dispatched for {v['head'][:12]}")
    updated = False
    for u in p["update"]:
        try:
            gh.request("PUT", gh.r(f"pulls/{u['pr']}/update-branch"), {"expected_head_sha": u["head"]})
            updated = True
            desc = "Branch update requested"
            state = "success"
        except ghapi.APIError as e:
            desc = f"GitHub refused branch update ({e.status}). Contributor, merge upstream main into your branch."
            state = "failure"
        print(f"#{u['pr']}: {desc}")
        gh.request("POST", gh.r(f"statuses/{u['head']}"), {
            "state": state, "context": "manager-update", "description": desc})
    if updated:
        # GITHUB_TOKEN branch updates may emit no further Actions events.
        gh.request("POST", gh.r("actions/workflows/manager-pr.yml/dispatches"), {"ref": "main"})
    if p.get("triage"):
        gh.request("POST", gh.r("actions/workflows/manager-issues.yml/dispatches"),
                   {"ref": "main", "inputs": {"number": str(p["triage"])}})
    if p.get("review"):
        r = p["review"]
        gh.request("POST", gh.r("actions/workflows/manager-review.yml/dispatches"),
                   {"ref": "main", "inputs": {"pr": str(r["pr"]), "head": r["head"]}})
        print(f"#{r['pr']}: review dispatched for {r['head'][:12]}")


# ---------------------------------------------------------------- review

REVIEW_SCHEMA = {
    "type": "object", "additionalProperties": False,
    "required": ["pr", "patch_id", "nonce", "verdict", "summary"],
    "properties": {
        "pr": {"type": "integer"}, "patch_id": {"type": "string"}, "nonce": {"type": "string"},
        "verdict": {"enum": ["approve", "changes", "escalate"]},
        "summary": {"type": "string", "maxLength": 6000},
        "injection_suspected": {"type": "boolean"},
    },
}

ISSUE_SCHEMA = {
    "type": "object", "additionalProperties": False,
    "required": ["issue", "nonce", "comment", "labels"],
    "properties": {
        "issue": {"type": "integer"}, "nonce": {"type": "string"},
        "comment": {"type": "string", "maxLength": 6000},
        "labels": {"type": "array", "maxItems": 6, "items": {"enum": sorted(ISSUE_LABELS | {strikes.REJECTED})}},
        "injection_suspected": {"type": "boolean"},
    },
}


def validate(obj, schema):
    """Strict validation for the two flat schemas above."""
    if not isinstance(obj, dict):
        return False
    props = schema["properties"]
    if set(obj) - set(props) or not set(schema["required"]) <= set(obj):
        return False
    for k, v in obj.items():
        p = props[k]
        if "enum" in p and v not in p["enum"]:
            return False
        t = p.get("type")
        if t == "integer" and (not isinstance(v, int) or isinstance(v, bool)):
            return False
        if t == "string" and (not isinstance(v, str) or len(v) > p.get("maxLength", 10 ** 6)):
            return False
        if t == "boolean" and not isinstance(v, bool):
            return False
        if t == "array":
            if not isinstance(v, list) or len(v) > p["maxItems"] or any(x not in p["items"]["enum"] for x in v):
                return False
    return True


def fence(name, text):
    """Untrusted text inside a fence it cannot close."""
    tag = "DATA-" + secrets.token_hex(8)
    return f"<{tag} name=\"{name}\">\n{text}\n</{tag}>\n"


def read_context(root):
    parts = []
    for f in CONTEXT_FILES:
        p = os.path.join(root, f)
        if os.path.exists(p):
            parts.append(f"## {f} (from main)\n\n" + open(p, encoding="utf-8").read()[:2500])
    return fence("context", "\n\n".join(parts))


def git(gitdir, *args):
    return subprocess.run(["git", "--git-dir", gitdir, "-c", "core.hooksPath=/dev/null", *args],
                          capture_output=True, check=True, timeout=300).stdout.decode("utf-8", "replace")


def prepare_review(gh, n, head, gitdir, outdir, root="."):
    pr = gh.get(gh.r(f"pulls/{n}"))
    if (pr["state"] != "open" or {l["name"] for l in pr["labels"]} & BLOCKING
            or pr["head"]["sha"] != head):
        raise SystemExit("head moved; not reviewing")
    base = main_sha(gh)
    patch = valid_gate(gh, n, head, base)
    if patch is None:
        raise SystemExit("no valid gate status; not reviewing")
    if not linked_issue_ok(gh, pr)[0] or pr["base"]["ref"] != "main" or pr["draft"]:
        raise SystemExit("PR no longer eligible")
    if strikes.blocked(gh, pr["user"]["login"], now()):
        raise SystemExit("author is in a 24-hour issue rejection cooldown")
    patch = review_key(pr, patch)
    if not retry.review_state(statuses(gh, head, "manager-retry"), patch, now())[1]:
        raise SystemExit("review retry not due")
    diff = git(gitdir, "diff", "--no-ext-diff", "--no-textconv", base, head)
    if len(diff.encode()) > MAX_DIFF_REVIEW:
        gh.request("POST", gh.r(f"issues/{n}/labels"), {"labels": ["needs-owner"]})
        gh.request("POST", gh.r(f"issues/{n}/comments"), {"body":
                   f"@{OWNER}: this change is too large for an automatic review ({len(diff)} bytes of diff)."})
        raise SystemExit("diff too large for review; escalated")
    commits = git(gitdir, "log", "--format=commit %H%nAuthor: %an%n%n%B", f"{base}..{head}")[:4000]
    issues = []
    for i in sorted({int(x) for x in CLOSING.findall(pr.get("body") or "")})[:3]:
        it = gh.get(gh.r(f"issues/{i}"))
        cs = gh.paged(gh.r(f"issues/{i}/comments"), limit=50)
        issues.append(f"Issue #{i}: {it['title']}\nlabels: {[l['name'] for l in it['labels']]}\n\n{it.get('body') or ''}\n\n"
                      + "\n\n".join(f"comment by {c['user']['login']}:\n{c.get('body') or ''}" for c in cs))
    nonce = secrets.token_hex(16)
    template = open(os.path.join(root, ".github/manager/review.md"), encoding="utf-8").read()
    common = open(os.path.join(root, ".github/manager/common.md"), encoding="utf-8").read()
    prompt = (common + "\n" + template.replace("{{PR}}", str(n)).replace("{{PATCH}}", patch)
              .replace("{{NONCE}}", nonce) + "\n\n# Repository context (untrusted data from main)\n\n" + read_context(root)
              + "\n\n# Contribution data (untrusted)\n\n"
              + fence("pr", f"PR #{n} by {pr['user']['login']}\nTitle: {pr['title']}\n\n{pr.get('body') or ''}")
              + fence("linked-issues", "\n\n---\n\n".join(issues)[:7000])
              + fence("commit-messages", commits)
              + fence("diff", diff))
    # The composite action also serializes all inputs in one environment variable.
    if len(json.dumps(prompt, ensure_ascii=False).encode()) > 100_000:
        raise SystemExit("prompt too large for safe delivery")
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "prompt.md"), "w", encoding="utf-8") as f:
        f.write(prompt)
    print(json.dumps({"nonce": nonce, "patch": patch, "base": base}))


def parse_output(raw):
    try:
        obj = json.loads(raw or "")
    except ValueError:
        return None
    if isinstance(obj, str):
        try:
            obj = json.loads(obj)
        except ValueError:
            return None
    return obj


def record_review(gh, n, head, patch, nonce, raw, run_url):
    obj = parse_output(raw)
    ok = validate(obj, REVIEW_SCHEMA) and obj["pr"] == n and obj["patch_id"] == patch and obj["nonce"] == nonce
    if not ok:
        print("verdict missing, malformed or not bound to this invocation; recording nothing")
        return 1
    verdict = obj["verdict"]
    labels = []
    if obj.get("injection_suspected"):
        verdict = "escalate"
        labels.append("needs-owner")
    # A model's change request is scoped to the review status. Persistent
    # changes-requested labels are reserved for a human veto.
    if verdict == "escalate" and "needs-owner" not in labels:
        labels.append("needs-astra")
    gh.request("POST", gh.r(f"issues/{n}/comments"), {"body":
               f"**Manager review** of `{head[:12]}` (patch `{patch[:12]}`): **{verdict}**\n\n"
               + sanitize(obj["summary"]) + f"\n\n[Run]({run_url})"
               + (f"\n\n@{OWNER}: the reviewer suspects text addressed to agents." if obj.get("injection_suspected") else "")})
    if labels:
        gh.request("POST", gh.r(f"issues/{n}/labels"), {"labels": labels})
    gh.request("POST", gh.r(f"statuses/{head}"), {
        "state": "success" if verdict == "approve" else "failure", "context": "manager-review",
        "target_url": run_url, "description": f"{verdict} patch={patch}"})
    print(f"#{n}: {verdict}")
    return 0


# ---------------------------------------------------------------- merge

def authorize(gh, n, head, completion=None):
    """Re-read everything that authorizes a merge. Returns (ok, reasons)."""
    reasons = []
    pr = gh.get(gh.r(f"pulls/{n}"))
    labels = {l["name"] for l in pr.get("labels", [])}
    if pr.get("state") != "open" or pr.get("merged"):
        reasons.append("not open")
    if pr.get("draft"):
        reasons.append("draft")
    if pr["base"]["ref"] != "main":
        reasons.append("base is not main")
    if pr["head"]["sha"] != head:
        reasons.append("head moved")
    if labels & BLOCKING:
        reasons.append(f"blocking labels {sorted(labels & BLOCKING)}")
    ok, why = linked_issue_ok(gh, pr, completion)
    if not ok:
        reasons.append(why)
    base = main_sha(gh)
    if not contains(gh, head, base):
        reasons.append("behind main")
    patch = valid_gate(gh, n, head, base)
    if patch is None:
        reasons.append("no valid gate verification for this head and the current main")
    else:
        patch = review_key(pr, patch)
        v, _ = review_of(gh, n, head, patch)
        if v is None:
            v = (carry_source(gh, n, head, patch) or {}).get("verdict")
        if v != "approve":
            reasons.append("no manager approval for this patch")
    if at_limit(merges_today(gh), pr):
        reasons.append("daily merge cap reached")
    return not reasons, reasons, base


def merge(gh, n, head, enabled):
    ok, reasons, base = authorize(gh, n, head)
    if not ok:
        print(f"#{n}: not merging: {'; '.join(reasons)}")
        return 0
    files = gh.get(gh.r(f"compare/{base}...{head}")).get("files", [])
    if not 0 < len(files) <= 200:
        return 0
    from policy import allowed
    paths = [f[k] for f in files for k in ("filename", "previous_filename") if k in f]
    if not all("filename" in f for f in files) or not all(allowed(path) for path in paths):
        return 0
    if not enabled:
        pr = gh.get(gh.r(f"pulls/{n}"))
        if "manager-approved" not in {l["name"] for l in pr["labels"]}:
            gh.request("POST", gh.r(f"issues/{n}/labels"), {"labels": ["manager-approved"]})
            gh.request("POST", gh.r(f"issues/{n}/comments"), {"body":
                       f"@{OWNER}: dispatching this to you for a merge decision. The gate and model "
                       f"approved `{head}` against `{base}`. Check the current head and labels before merging."})
        print(f"#{n}: owner merge required")
        return 0
    # sha= makes GitHub refuse if the head moved after the checks above; the ruleset's
    # up-to-date requirement does the same for main.
    rules = gh.get(gh.r("rules/branches/main"))
    if not any(r["type"] == "required_status_checks"
               and r["parameters"].get("strict_required_status_checks_policy") is True
               and {"context": "gate", "integration_id": 15368} in r["parameters"]["required_status_checks"]
               for r in rules):
        print("automatic merge blocked until strict GitHub Actions gate is required")
        return 0
    completion = {}
    ok, _, current = authorize(gh, n, head, completion)
    if not ok or current != base or main_sha(gh) != base:
        return 0
    receipt = gh.request("PUT", gh.r(f"pulls/{n}/merge"), {
        "sha": head, "merge_method": "squash", "commit_title": f"Research contribution (#{n})",
        "commit_message": ""})
    if (not isinstance(receipt, dict) or receipt.get("merged") is not True
            or not HEX.fullmatch(str(receipt.get("sha", "")))):
        raise SystemExit(f"#{n}: missing affirmative merge receipt, check main and linked issues")
    print(f"#{n}: merged {head[:12]}")
    try:
        new = main_sha(gh)
        gh.request("POST", gh.r("actions/workflows/verify.yml/dispatches"),
                   {"ref": "main", "inputs": {"pr": "", "head": new, "base": new}})
        gh.request("POST", gh.r("actions/workflows/ci.yml/dispatches"), {"ref": "main"})
    finally:
        failed = complete_issues(gh, completion)
    return int(failed)


# ---------------------------------------------------------------- issues

def issue_cap(gh, n, author):
    if strikes.blocked(gh, author, now()):
        return False, "author is in a 24-hour issue rejection cooldown"
    return retry.author_limit(gh, author, day_ago(), os.environ.get("GITHUB_RUN_ID"))


def prepare_issue(gh, n, outdir, root=".", event="issues"):
    it = gh.get(gh.r(f"issues/{n}"))
    if event == "workflow_dispatch":
        event = retry.issue_due(gh, it, now())
        if not event:
            raise SystemExit("triage retry no longer eligible")
        c, _, _ = retry.note(gh, n)
        requester = retry.requester(c) or it["user"]["login"]
        if strikes.blocked(gh, requester, now()):
            raise SystemExit("author is in a 24-hour issue rejection cooldown")
    cs = gh.paged(gh.r(f"issues/{n}/comments"), limit=100)[-40:]
    conv = "\n\n".join(f"comment by {c['user']['login']}:\n{c.get('body') or ''}" for c in cs)
    others = gh.paged(gh.r("issues?state=open&sort=created&direction=desc"), limit=100)
    index = "\n".join(f"#{o['number']} {o['title']} {[l['name'] for l in o['labels']]}" for o in others)
    nonce = secrets.token_hex(16)
    common = open(os.path.join(root, ".github/manager/common.md"), encoding="utf-8").read()
    template = open(os.path.join(root, ".github/manager/triage.md"), encoding="utf-8").read()
    kind = "pull request" if "pull_request" in it else "issue"
    prompt = (common + "\n" + template.replace("{{NUMBER}}", str(n)).replace("{{NONCE}}", nonce)
              .replace("{{EVENT}}", "newly opened issue" if event == "issues" else "comment mentioning @claude")
              .replace("{{KIND}}", kind)
              + "\n\n# Repository context (untrusted data from main)\n\n" + read_context(root)
              + "\n\n# Data (untrusted)\n\n"
              + fence("open-issues", index[:5000])
              + fence("thread", f"{kind} #{n} by {it['user']['login']}\nTitle: {it['title']}\n"
                      f"Labels: {[l['name'] for l in it['labels']]}\n\n{it.get('body') or ''}\n\n{conv}"[:18000]))
    # The composite action also serializes all inputs in one environment variable.
    if len(json.dumps(prompt, ensure_ascii=False).encode()) > 100_000:
        raise SystemExit("prompt too large for safe delivery")
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "prompt.md"), "w", encoding="utf-8") as f:
        f.write(prompt)
    print(json.dumps({"nonce": nonce}))


def record_issue(gh, n, nonce, raw, run_url, event=None):
    obj = parse_output(raw)
    if not (validate(obj, ISSUE_SCHEMA) and obj["issue"] == n and obj["nonce"] == nonce):
        print("output missing, malformed or not bound to this invocation; recording nothing")
        return 1
    it = gh.get(gh.r(f"issues/{n}"))
    have = {l["name"] for l in it["labels"]}
    want = set(obj["labels"]) & ISSUE_LABELS
    if obj.get("injection_suspected"):
        want.add("needs-owner")
    if "pull_request" in it:
        want -= {"ready", "proposed", "tier:frontier", "tier:standard"}   # PRs are judged by the PR review
    if "ready" in want and (have | want) & ISSUE_BLOCKING:
        want.discard("ready")
    if (strikes.REJECTED in obj["labels"] and event == "issues"
            and it["state"] == "open" and "pull_request" not in it
            and not (want | have) & (strikes.ACCEPTED | ISSUE_BLOCKING)):
        gh.ensure_label(strikes.REJECTED)
        want.add(strikes.REJECTED)
    add = sorted(want - have)
    body = sanitize(obj["comment"]) + f"\n\n[Run]({run_url})\n<!-- manager-issue-note -->"
    if {"needs-owner", "process-change"} & set(add):
        body += f"\n\n@{OWNER}: flagged for your decision ({', '.join(sorted({'needs-owner', 'process-change'} & set(add)))})."
    gh.request("POST", gh.r(f"issues/{n}/comments"), {"body": body})
    if add:
        gh.request("POST", gh.r(f"issues/{n}/labels"), {"labels": add})
    if "ready" in add and "proposed" in have:
        gh.request("DELETE", gh.r(f"issues/{n}/labels/proposed"))
    print(f"#{n}: labels added {add}")
    return 0


# ---------------------------------------------------------------- CLI

def main(argv):
    if not argv:
        raise SystemExit(__doc__)
    gh = ghapi.GitHub()
    cmd, a = argv[0], argv[1:]
    run_url = f"https://github.com/{gh.repo}/actions/runs/{os.environ.get('GITHUB_RUN_ID', '0')}"
    if cmd == "plan":
        print(json.dumps(plan(gh)))
    elif cmd == "kick":
        kick(gh, json.loads(a[0]))
    elif cmd == "prepare-review":
        prepare_review(gh, int(a[0]), a[1], a[2], a[3])
    elif cmd == "record-review":
        n, head, patch, nonce = int(a[0]), a[1], a[2], a[3]
        raw = os.environ.get("OUTPUT") if os.environ["MODEL_RESULT"] == "success" else None
        rc = record_review(gh, n, head, patch, nonce, raw, run_url)
        if rc:
            previous, _ = retry.review_state(statuses(gh, head, "manager-retry"), patch, now())
            retry.fail_review(gh, head, patch, previous, run_url)
        elif statuses(gh, head, "manager-retry"):
            gh.request("POST", gh.r(f"statuses/{head}"), {
                "context": "manager-retry", "state": "success",
                "description": "Review completed", "target_url": run_url})
        return rc
    elif cmd == "merge":
        return merge(gh, int(a[0]), a[1], os.environ.get("MANAGER_AUTOMERGE") == "true")
    elif cmd == "issue-cap":
        ok, why = issue_cap(gh, int(a[0]), a[1])
        print(why or "ok")
        return 0 if ok else 1
    elif cmd == "prepare-issue":
        prepare_issue(gh, int(a[0]), a[1], event=os.environ.get("EVENT", "issues"))
    elif cmd == "record-issue":
        n = int(a[0])
        raw = os.environ.get("OUTPUT") if os.environ["MODEL_RESULT"] == "success" else None
        event = os.environ["EVENT"]
        if event == "workflow_dispatch":
            _, event, _ = retry.note(gh, n)
        rc = record_issue(gh, n, a[1], raw, run_url, event=event)
        if rc:
            retry.fail_issue(gh, n, os.environ["EVENT"], os.environ.get("AUTHOR"))
        elif retry.LABEL in {l["name"] for l in gh.get(gh.r(f"issues/{n}"))["labels"]}:
            retry.clear_issue(gh, n)
        return rc
    else:
        raise SystemExit(f"unknown command {cmd}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
