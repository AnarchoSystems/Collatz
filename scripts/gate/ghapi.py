"""Minimal GitHub REST client (urllib only) and text sanitizers shared by the
trusted process scripts. Tests substitute a fake with the same methods."""
import json
import os
import re
import urllib.error
import urllib.parse
import urllib.request

OWNER = "AnarchoSystems"
BOT = "github-actions[bot]"


class APIError(Exception):
    def __init__(self, status, text):
        super().__init__(f"HTTP {status}: {text[:200]}")
        self.status = status


class GitHub:
    def __init__(self, repo=None, token=None):
        self.repo = repo or os.environ["GITHUB_REPOSITORY"]
        self.token = token or os.environ["GH_TOKEN"]

    def request(self, method, path, body=None):
        url = path if path.startswith("https://") else f"https://api.github.com/{path.lstrip('/')}"
        data = json.dumps(body).encode() if body is not None else None
        req = urllib.request.Request(url, data=data, method=method, headers={
            "Authorization": f"Bearer {self.token}", "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "collatz-gate"})
        try:
            with urllib.request.urlopen(req, timeout=60) as r:
                raw = r.read()
                return json.loads(raw) if raw else None
        except urllib.error.HTTPError as e:
            raise APIError(e.code, e.read().decode(errors="replace"))

    def get(self, path):
        return self.request("GET", path)

    def ensure_label(self, name):
        try:
            self.get(self.r(f"labels/{name}"))
        except APIError as error:
            if error.status != 404:
                raise
            try:
                self.request("POST", self.r("labels"), {"name": name, "color": "dbab09"})
            except APIError as collision:
                if collision.status != 422:
                    raise
                self.get(self.r(f"labels/{name}"))

    def paged(self, path, limit=1000):
        out, page = [], 1
        sep = "&" if "?" in path else "?"
        while len(out) < limit:
            got = self.get(f"{path}{sep}per_page=100&page={page}")
            items = got if isinstance(got, list) else next(v for v in got.values() if isinstance(v, list))
            out += items
            if len(items) < 100:
                break
            page += 1
        return out[:limit]

    def r(self, sub):
        return f"repos/{self.repo}/{sub}"


SECRETISH = re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|sk-ant-[A-Za-z0-9_\-]{10,}"
                       r"|eyJ[A-Za-z0-9_\-]{20,}\.[A-Za-z0-9_\-]{10,}|-----BEGIN [A-Z ]*PRIVATE KEY-----"
                       r"|[A-Za-z0-9+/]{120,})")
HIDDEN = re.compile("[​-‏‪-‮⁠-⁤⁦-⁩﻿\U000e0000-\U000e007f]")


def sanitize(text, limit=6000):
    """Make model or contributor text safe to post: no markers, no hidden text,
    no mentions, no credential-like strings, bounded length."""
    t = HIDDEN.sub("", str(text or ""))
    t = SECRETISH.sub("[redacted]", t)
    t = re.sub(r"<!--|-->", "", t)
    t = re.sub(r"(?i)manager-(record|review|triage)|verify-note", "marker", t)
    t = re.sub(r"(?<![\w`])@([A-Za-z0-9][A-Za-z0-9-]*(?:/[A-Za-z0-9-]+)?)", r"`@\1`", t)
    if len(t) > limit:
        t = t[:limit] + "\n\n[truncated]"
    return t


def quote(text, limit=3000):
    """Contributor-derived text as an inert code block."""
    t = sanitize(text, limit).replace("```", "'''")
    return "```text\n" + t + "\n```"
