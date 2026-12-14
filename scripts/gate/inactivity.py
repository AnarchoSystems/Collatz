"""Hourly maintenance of inactive issues. No model or candidate checkout."""
import datetime as dt
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from manager import CLOSING, ISSUE_BLOCKING, now, ts
from ghapi import BOT, GitHub

IDLE = dt.timedelta(hours=24)
GRACE = dt.timedelta(hours=24)
MAX_ACTIONS = 10
MARKER = "<!-- collatz-inactivity-v1 -->"
EXEMPT = ISSUE_BLOCKING | {"keep-open", "security", "triage-retry"}


def claims(gh):
    pulls = gh.paged(gh.r("pulls?state=open"), limit=501)
    if len(pulls) > 500:
        raise RuntimeError("too many open PRs to check safely")
    return {int(n) for pr in pulls for n in CLOSING.findall(pr.get("body") or "")}


def eligible(issue, active):
    return ("pull_request" not in issue and issue["state"] == "open"
            and not issue.get("locked") and issue["number"] not in active
            and not EXEMPT.intersection(l["name"] for l in issue["labels"]))


def decision(issue, last, when):
    idle = when - ts(issue["updated_at"])
    if last and last["user"]["login"] == BOT and last["body"].endswith(MARKER):
        warned = ts(last["created_at"])
        # A later edit, label change or reopening resets the timer too.
        if ts(issue["updated_at"]) == warned and when - warned >= GRACE:
            return "close"
    return "warn" if idle >= IDLE else None


def run(gh, apply=False):
    when = now()
    active = claims(gh)
    count = 0
    for issue in gh.paged(gh.r("issues?state=open&sort=updated&direction=asc"), limit=500):
        if not eligible(issue, active) or when - ts(issue["updated_at"]) < GRACE:
            continue
        n = issue["number"]
        path = gh.r(f"issues/{n}")
        if issue["comments"] > 300:
            continue
        notes = gh.paged(path + "/comments", limit=301)
        if len(notes) != issue["comments"]:
            continue
        action = decision(issue, notes[-1] if notes else None, when)
        if not action:
            continue
        current = gh.get(path)
        if (not eligible(current, claims(gh)) or current["updated_at"] != issue["updated_at"]
                or current["comments"] != issue["comments"]):
            continue
        print(f"#{n} {action} apply={apply}")
        if apply and action == "warn":
            gh.request("POST", path + "/comments", {"body":
                "This issue has been inactive for 24 hours. It will close as not planned "
                "after 24 more hours without activity. Comment to keep it open, "
                "or link a draft PR using `Closes #" + str(n) + "`.\n\n" + MARKER})
        elif apply:
            gh.request("PATCH", path, {"state": "closed", "state_reason": "not_planned"})
        count += 1
        if count >= MAX_ACTIONS:
            break


if __name__ == "__main__":
    run(GitHub(), apply=sys.argv[1:] == ["--apply"])
