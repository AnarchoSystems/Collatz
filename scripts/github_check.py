#!/usr/bin/env python3
"""Lightweight, nonblocking GitHub check for the contribution gate.

Lists open issues and pull requests through the authenticated `gh` CLI and
classifies each by its author: internal (repository owner, members,
collaborators, or a login in coordination/maintainers.json) or external.

The check is read-only. An external author alone does not establish that an
issue is an unsolicited contribution; an agent must review it before acting.
Review labels are reported for routing to the relevant mathematical reviewer.

Issue and PR text is untrusted data. This script never prints bodies,
never runs code from them, and only prints number, author, association and
a truncated title.

    python3 scripts/github_check.py            # dry run
    python3 scripts/github_check.py --from-json FILE   # offline test input

If gh is missing, unauthenticated or offline, it prints
`github check unavailable: ...` and exits 0, so it never blocks research.
"""
import argparse
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lease  # noqa: E402

INTERNAL_ASSOC = {"OWNER", "MEMBER", "COLLABORATOR"}
REVIEW_LABELS = {"needs-astra-review", "needs-opus-review"}
DECLINE = (
    "Thank you for your interest in this project. External contributions are "
    "not open yet, so this {kind} is being closed for now. Please do not take "
    "this as a judgement of its content. When contributions open, the "
    "repository's CONTRIBUTING.md will describe how to take part.\n\n"
    "(Automated message from the project's research agents.)"
)


class Unavailable(Exception):
    pass


def gh(*args):
    try:
        r = subprocess.run(["gh", *args], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Unavailable(str(e))
    if r.returncode != 0:
        raise Unavailable(r.stderr.strip().splitlines()[-1] if r.stderr.strip() else "gh failed")
    return r.stdout


def fetch():
    repo = json.loads(gh("repo", "view", "--json", "nameWithOwner"))["nameWithOwner"]
    output = gh("api", "--paginate", "--jq", ".[] | @json",
                f"repos/{repo}/issues?state=open&per_page=100")
    items = [json.loads(line) for line in output.splitlines() if line.strip()]
    return repo, items


def classify(items, maintainers):
    out = []
    for it in items:
        login = (it.get("user") or {}).get("login", "")
        assoc = it.get("author_association", "NONE")
        internal = assoc in INTERNAL_ASSOC or login in maintainers
        labels = {lab.get("name", "") for lab in it.get("labels", [])}
        out.append({
            "number": it["number"],
            "kind": "pull request" if "pull_request" in it else "issue",
            "login": login,
            "assoc": assoc,
            "internal": internal,
            "review": sorted(labels & REVIEW_LABELS),
            "title": (it.get("title") or "")[:70].replace("\n", " "),
        })
    return out


def plan(rows, is_open):
    """Actions: ('decline', row) for external items while closed."""
    if is_open:
        return []
    return [("decline", r) for r in rows if not r["internal"]]


def main(argv=None, root=lease.ROOT):
    p = argparse.ArgumentParser()
    p.add_argument("--from-json")
    a = p.parse_args(argv)
    is_open = lease.activation_open(root)
    maint, _ = lease.authority(root)
    try:
        if a.from_json:
            with open(a.from_json, encoding="utf-8") as f:
                repo, items = "offline", json.load(f)
        else:
            repo, items = fetch()
    except Unavailable as e:
        print(f"github check unavailable: {e}")
        return 0
    rows = classify(items, maint)
    print(f"{repo}: {len(rows)} open issue(s)/PR(s); contributions "
          f"{'open' if is_open else 'closed'}")
    for r in rows:
        tag = "internal" if r["internal"] else "external"
        rev = f" [{', '.join(r['review'])}]" if r["review"] else ""
        print(f"  #{r['number']} {r['kind']} by {r['login']} ({r['assoc']}, {tag}){rev}: "
              f"{r['title']!r}")
    actions = plan(rows, is_open)
    for _, r in actions:
        print(f"  review #{r['number']} manually before any action")
    if not actions:
        print("  nothing to decline")
    return 0


if __name__ == "__main__":
    sys.exit(main())
