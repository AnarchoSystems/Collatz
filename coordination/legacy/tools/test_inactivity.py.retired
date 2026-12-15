import datetime as dt
import unittest
from unittest.mock import Mock, patch

import inactivity as m


class InactivityTest(unittest.TestCase):
    def setUp(self):
        self.now = m.now().replace(microsecond=0)
        self.issue = dict(number=4, state="open", labels=[], comments=0,
                          updated_at=(self.now - m.IDLE).isoformat())
        self.gh = Mock()
        self.gh.r.side_effect = lambda x: x
        self.gh.get.return_value = self.issue
        self.notes = []
        self.prs = []
        self.gh.paged.side_effect = lambda path, limit: (
            self.prs if path.startswith("pulls") else self.notes if path.endswith("comments") else [self.issue])

    def warn(self, age=m.GRACE, user=m.BOT):
        t = (self.now - age).isoformat()
        self.issue.update(comments=1, updated_at=t)
        self.notes.append(dict(user=dict(login=user), body=m.MARKER, created_at=t))

    def check(self, expected=None, apply=True):
        with patch.object(m, "now", return_value=self.now):
            m.run(self.gh, apply)
        if expected:
            self.assertEqual(self.gh.request.call_args.args[0], expected)
        else:
            self.gh.request.assert_not_called()

    def test_idle_threshold(self):
        self.issue["updated_at"] = (self.now - dt.timedelta(hours=23, minutes=59)).isoformat()
        self.check()
        self.assertEqual(m.IDLE, dt.timedelta(hours=24))
        self.assertEqual(m.GRACE, dt.timedelta(hours=24))

    def test_idle_warning(self):
        self.check("POST")

    def test_manual_run_read_only(self):
        self.check(apply=False)

    def test_warning_grace(self):
        self.warn(m.GRACE - dt.timedelta(seconds=1))
        self.check()

    def test_close_only_after_warning(self):
        self.warn()
        self.check("PATCH")
        self.assertEqual(self.gh.request.call_args.args[2]["state_reason"], "not_planned")

    def test_fake_warning(self):
        self.warn(user="contributor")
        self.check("POST")

    def test_later_activity(self):
        self.warn(m.GRACE + dt.timedelta(days=1))
        self.issue.update(updated_at=(self.now - m.GRACE).isoformat())
        self.check("POST")

    def test_claimed(self):
        self.warn()
        self.prs.append(dict(draft=True, body="Closes #4"))
        self.check()

    def test_reread(self):
        self.warn()
        self.gh.get.return_value = dict(self.issue, comments=2)
        self.check()

    def test_exempt(self):
        for extra in [dict(pull_request={}), dict(locked=True), dict(labels=[dict(name="hold")])]:
            self.assertFalse(m.eligible(dict(self.issue, **extra), set()))
