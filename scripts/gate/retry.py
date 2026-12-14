"""Model cooldowns. These records can delay work, never authorize a merge."""
import datetime as dt
import re
from urllib.parse import quote

from ghapi import BOT, APIError

LABEL = "triage-retry"
PREFIX = "<!-- collatz-triage-retry "
REVIEW = re.compile(r"retry ([0-9a-f]{40}) ([1-9][0-9]?)$")
NOTE = re.compile(r"<!-- collatz-triage-retry (issues|issue_comment) ([1-9][0-9]?) -->\n")
UTC = dt.timezone.utc


def delay(attempt):
    return min(dt.timedelta(minutes=30 * 2 ** min(9, attempt - 1)), dt.timedelta(days=7))


def due(when, attempt):
    return dt.datetime.fromisoformat(when.replace("Z", "+00:00")) + delay(attempt)


def review_state(statuses, patch, now):
    for status in statuses:
        m = REVIEW.fullmatch(status.get("description") or "")
        if m and m[1] == patch:
            count = int(m[2])
            return count, due(status["created_at"], count) <= now
    return 0, True


def fail_review(gh, head, patch, previous, url):
    attempt = min(10, previous + 1)
    gh.request("POST", gh.r(f"statuses/{head}"), {
        "context": "manager-retry", "state": "error",
        "description": f"retry {patch} {attempt}", "target_url": url})


def note(gh, n):
    comments = gh.paged(gh.r(f"issues/{n}/comments"), limit=501)
    if len(comments) > 500:
        raise ValueError("cannot establish retry state")
    for c in reversed(comments):
        if c["user"]["login"] == BOT and (m := NOTE.match(c["body"])):
            return c, m[1], int(m[2])
    return None, None, 0


def issue_due(gh, issue, now):
    labels = {l["name"] for l in issue["labels"]}
    if (issue["state"] != "open" or issue.get("locked") or LABEL not in labels
            or labels & {"hold", "needs-owner", "process-change"}):
        return None
    c, event, count = note(gh, issue["number"])
    if c and due(c["updated_at"], count) <= now:
        return event
    return None


def fail_issue(gh, n, event):
    issue = gh.get(gh.r(f"issues/{n}"))
    if issue["state"] != "open":
        return
    c, previous, count = note(gh, n)
    event = previous or event
    if event not in {"issues", "issue_comment"}:
        raise ValueError("missing original event")
    attempt = min(10, count + 1)
    minutes = int(delay(attempt).total_seconds() // 60)
    body = (f"{PREFIX}{event} {attempt} -->\n"
            f"The manager could not complete its response. Automatic retry in at least {minutes} minutes. "
            "No new comment is needed.")
    if c:
        gh.request("PATCH", gh.r(f"issues/comments/{c['id']}"), {"body": body})
    else:
        gh.request("POST", gh.r(f"issues/{n}/comments"), {"body": body})
    if LABEL not in {l["name"] for l in issue["labels"]}:
        try:
            gh.get(gh.r(f"labels/{LABEL}"))
        except APIError as e:
            if e.status != 404:
                raise
            try:
                gh.request("POST", gh.r("labels"), {"name": LABEL, "color": "dbab09"})
            except APIError as collision:
                if collision.status != 422:
                    raise
                gh.get(gh.r(f"labels/{LABEL}"))
        gh.request("POST", gh.r(f"issues/{n}/labels"), {"labels": [LABEL]})


def clear_issue(gh, n):
    c, _, _ = note(gh, n)
    if c:
        gh.request("PATCH", gh.r(f"issues/comments/{c['id']}"), {"body": "Manager response completed."})
    try:
        gh.request("DELETE", gh.r(f"issues/{n}/labels/{LABEL}"))
    except APIError as e:
        if e.status != 404:
            raise


def author_limit(gh, author, since, current):
    # Filter by originating actor at GitHub. Automatic retries use the
    # workflow bot and do not consume additional user requests.
    path = gh.r("actions/workflows/manager-issues.yml/runs?actor=" + quote(author, safe="")
                + "&created=%3E%3D" + since.strftime("%Y-%m-%dT%H:%M:%SZ"))
    history = gh.paged(path, limit=1000)
    if len(history) >= 1000:
        return False, "incomplete author history"
    used = sum(str(r["id"]) != current and r.get("conclusion") != "skipped"
               and (r.get("actor") or r["triggering_actor"])["login"].casefold() == author.casefold()
               for r in history)
    if used < 10:
        return True, ""
    if used >= 100:
        return False, "per-author daily cap"
    if not re.fullmatch(r"[a-zA-Z0-9-]+", author):
        return False, "unrecognized author"
    query = quote(f"repo:{gh.repo} is:pr is:merged base:main author:{author}", safe="")
    result = gh.get("search/issues?q=" + query + "&per_page=1")
    if not result.get("incomplete_results", True) and result["items"]:
        pr = gh.get(gh.r(f"pulls/{int(result['items'][0]['number'])}"))
        if pr.get("merged_at") and pr["base"]["ref"] == "main" and pr["user"]["login"].casefold() == author.casefold():
            return True, ""
    return False, "new contributor daily cap"
