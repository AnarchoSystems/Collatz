"""Issue cooldown acceptance and provenance."""
import datetime as dt
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from ghapi import BOT, OWNER
from strikes import blocked


class History:
    def __init__(self):
        self.items = []
        self.events = {}
        self.now = dt.datetime(2026, 12, 14, tzinfo=dt.timezone.utc)

    def r(self, path):
        return path

    def get(self, path):
        assert "creator=Alice" in path
        return self.items

    def paged(self, path, limit):
        return self.events[int(path.split("/")[1])]

    def issue(self, number, label="rejected", hours=0, actor=BOT, **extra):
        self.items.append({"number": number, "user": {"login": "Alice"},
                           "labels": [{"name": label}], **extra})
        self.events[number] = [{"actor": {"login": actor}, "event": "labeled",
                                "label": {"name": label},
                                "created_at": (self.now - dt.timedelta(hours=hours)).isoformat()}]


class StrikesTest(unittest.TestCase):
    def test_three_strikes_expire_at_24_hours(self):
        h = History()
        h.issue(3, hours=1, actor=OWNER)
        h.issue(2, hours=40)
        self.assertFalse(blocked(h, "Alice", h.now))
        h.issue(1, hours=50)
        self.assertTrue(blocked(h, "Alice", h.now))
        self.assertFalse(blocked(h, "Alice", h.now + dt.timedelta(hours=23)))

    def test_accepted_issue_breaks_streak(self):
        h = History()
        h.issue(4)
        h.issue(3, label="ready")
        h.issue(2)
        h.issue(1)
        self.assertFalse(blocked(h, "Alice", h.now))

    def test_ignore_unreviewed_pr_inactivity_and_untrusted_label(self):
        h = History()
        h.issue(6, label="proposed")
        h.issue(5, label="proposed", state="closed", state_reason="not_planned")
        h.issue(4, pull_request={})
        h.issue(3, actor="Alice")
        h.issue(2)
        h.issue(1)
        self.assertFalse(blocked(h, "Alice", h.now))
        h.issue(0)
        self.assertTrue(blocked(h, "Alice", h.now))
