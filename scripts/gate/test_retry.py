"""Model failures should defer work without granting authority."""
from datetime import timedelta
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).parent))
import manager
import retry
from test_manager import FakeGH, BOT, HEAD, HEAD2, PATCH, NOW


class RetryTest(unittest.TestCase):
    def setUp(self):
        self.gh = FakeGH()
        self.gh.verified()
        self.key = manager.review_key(self.gh.pulls[7], PATCH)

    def test_intervals(self):
        self.assertEqual([retry.delay(i) // timedelta(minutes=1) for i in range(1, 13)],
                         [30, 60, 120, 240, 480, 960, 1920, 3840, 7680, 10080, 10080, 10080])

    def test_failed_job_cannot_return_approval(self):
        raw = json.dumps(dict(pr=7, nonce="n", verdict="approve", summary="ok", patch_id=self.key))
        with patch.object(manager.ghapi, "GitHub", return_value=self.gh), patch.dict(
                os.environ, MODEL_RESULT="failure", OUTPUT=raw):
            self.assertEqual(manager.main(["record-review", "7", HEAD, self.key, "n"]), 1)
        self.assertFalse(manager.statuses(self.gh, HEAD, "manager-review"))
        status = manager.statuses(self.gh, HEAD, "manager-retry")[0]
        self.assertEqual(status["state"], "error")
        self.assertEqual(status["description"], f"retry {self.key} 1")

    def test_cooldown_does_not_authorize_or_block_another_pr(self):
        retry.fail_review(self.gh, HEAD, self.key, 1, "url")
        status = self.gh.statuses[HEAD][0]
        status["created_at"] = NOW
        with patch.object(manager, "now", return_value=manager.ts(NOW) + timedelta(minutes=59)):
            p = manager.plan(self.gh)
            self.assertIsNone(p["merge"])
            self.assertIsNone(p["review"])
            self.gh.pulls[8] = dict(self.gh.pulls[7], number=8, head={"sha": HEAD2}, commits=[])
            self.gh.verified(head=HEAD2, pr=8)
            self.assertEqual(manager.plan(self.gh)["review"]["pr"], 8)
        with patch.object(manager, "now", return_value=manager.ts(NOW) + timedelta(hours=1)):
            self.assertEqual(manager.plan(self.gh)["review"]["pr"], 7)
        self.gh.pulls[7]["labels"] = [{"name": "hold"}]
        self.assertNotEqual(manager.plan(self.gh)["review"]["pr"], 7)

    def test_different_patch_does_not_inherit_delay(self):
        retry.fail_review(self.gh, HEAD, PATCH, 7, "url")
        self.assertEqual(manager.plan(self.gh)["review"]["pr"], 7)

    def test_issue_retry_requires_bot_state_and_live_authorization(self):
        it = self.gh.issues[3]
        it["labels"] = [{"name": retry.LABEL}]
        c = dict(id=14, user={"login": "untrusted"}, updated_at=NOW,
                 body="<!-- collatz-triage-retry issue_comment 2 -->\nwaiting")
        self.gh.comments[3] = [c]
        later = manager.ts(NOW) + timedelta(hours=1)
        self.assertIsNone(retry.issue_due(self.gh, it, later))
        c["user"]["login"] = BOT
        self.assertIsNone(retry.issue_due(self.gh, it, later-timedelta(seconds=1)))
        self.assertEqual(retry.issue_due(self.gh, it, later), "issue_comment")
        retry.fail_issue(self.gh, 3, "workflow_dispatch")
        self.assertIn("issue_comment 3", self.gh.posted[0][2]["body"])
        it["labels"].append({"name": "hold"})
        self.assertIsNone(retry.issue_due(self.gh, it, later))
        it["labels"].pop()
        it["state"] = "closed"
        self.assertIsNone(retry.issue_due(self.gh, it, later))

    def test_real_verdict_is_not_a_failure(self):
        self.gh.approved(verdict="changes")
        p = manager.plan(self.gh)
        self.assertIsNone(p["review"])
        self.assertIsNone(p["merge"])
