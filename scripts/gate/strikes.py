"""Use explicit issue decisions to limit model calls for repeat rejections."""
import datetime as dt
from urllib.parse import urlencode

from ghapi import BOT, OWNER

REJECTED = "rejected"
WINDOW = dt.timedelta(hours=24)
ACCEPTED = {"ready", "question", "bug", "process-change"}


def blocked(gh, author, now):
    cutoff = now - WINDOW
    # A recent rejection necessarily changes updated_at. Older submissions
    # still matter to the streak, so use creation order without a date filter.
    query = urlencode({"state": "all", "creator": author, "sort": "created", "direction": "desc"})
    count = 0
    recent = False
    for page in range(1, 21):
        issues = gh.get(gh.r(f"issues?{query}&per_page=100&page={page}"))
        for issue in issues:
            if "pull_request" in issue or issue["user"]["login"].casefold() != author.casefold():
                continue
            labels = {label["name"] for label in issue["labels"]}
            if labels & ACCEPTED or issue.get("state_reason") == "completed":
                return False
            if REJECTED not in labels:
                continue
            events = gh.paged(gh.r(f"issues/{issue['number']}/events"), limit=501)
            if len(events) > 500:
                continue
            decision = next((e for e in reversed(events)
                             if e["event"] in {"labeled", "unlabeled"}
                             and e.get("label", {}).get("name") == REJECTED), None)
            if not decision or decision["event"] != "labeled" or (
                    (decision.get("actor") or {}).get("login") not in {BOT, OWNER}):
                continue
            count += 1
            date = dt.datetime.fromisoformat(decision["created_at"].replace("Z", "+00:00"))
            recent |= date > cutoff
            if count == 3:
                return recent
        if len(issues) < 100:
            break
    return False
