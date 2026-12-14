import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import publication as p


def row(n):
    return dict(issue=n, pr=n+900, patch=str(n), key=str(n), merge=str(n))


def ledger(n):
    return dict(cursor="main", active=None, history=[], pending={}, held={},
                queue=[row(i) for i in range(n)])


class Publication(unittest.TestCase):
    def test_idle(self):
        state = ledger(99)
        before = p.dump(state)
        self.assertIsNone(p.scan(None, state, "main"))
        self.assertEqual(p.dump(state), before)

    def test_duplicates(self):
        state = ledger(99)
        for k in ("key", "issue", "patch"):
            self.assertFalse(p.enqueue(state, dict(row(100), **{k: row(1)[k]})))
        self.assertTrue(p.enqueue(state, row(99)))
        p.freeze(state, "main")
        self.assertIsNotNone(state["active"])

    def test_reverted(self):
        state = ledger(100)
        with patch.object(p, "retained", lambda r, end: r["issue"] != 1):
            self.assertIsNone(p.scan(None, state, "main"))
        self.assertEqual(len(state["queue"]), 99)
        self.assertIn("901", state["held"])

    def test_overflow_and_retry(self):
        state = ledger(205)
        with patch.object(p, "retained", return_value=True):
            batch = p.scan(None, state, "main")
        self.assertIsNone(p.scan(None, state, "main"))
        result = dict(batch=batch["id"], complete=False, report="x"*501)
        with self.assertRaises(ValueError):
            p.finish(state, dict(result, batch="wrong"))
        p.finish(state, result)
        self.assertEqual(len(state["queue"]), 205)
        self.assertEqual(p.scan(None, state, "main")["id"], batch["id"])
        files = p.finish(state, dict(result, complete=True))
        self.assertIn(state["reports"][0], files)
        self.assertEqual(len(state["history"]), 100)
        self.assertFalse(p.enqueue(state, row(2)))
        p.freeze(state, "main")
        self.assertEqual(state["active"]["rows"][0], row(100))
        self.assertEqual(len(state["queue"]), 105)

    def test_pending(self):
        state = ledger(0)
        state["pending"]["901"] = "sha"
        with patch.object(p, "classify", return_value=("pending", None)):
            p.scan(None, state, "main")
        self.assertTrue(state["pending"])
        with patch.object(p, "classify", return_value=("count", row(1))), patch.object(p, "retained", return_value=True):
            p.scan(None, state, "main")
        self.assertFalse(state["pending"])
        self.assertEqual(state["queue"], [row(1)])

    def test_pagination(self):
        class GH:
            def r(self, path):
                return path

            def get(self, path):
                return list(range(100)) if path.endswith("page=1") else [100]
        self.assertEqual(len(list(p.pages(GH(), "pulls"))), 101)

    def test_scope(self):
        for path in ("README.md", "Collatz/updates/A.md", "scripts/Audit.lean",
                     "Collatz/BACKLOG.md", ".github/workflows/test.yml"):
            with patch.object(p, "git", return_value=path):
                self.assertIsNone(p.evidence("a", "b"))
        with patch.object(p, "git", side_effect=["Collatz/A.lean", "+theorem foo : True := by trivial"]):
            self.assertTrue(p.evidence("a", "b"))

    def test_eligibility(self):
        class GH:
            def r(self, path):
                return path

            def get(self, path):
                return {"pulls/7": dict(merged_at="today", base={"ref": "main"},
                                       head={"sha": "head"}, merge_commit_sha="merge",
                                       body="Closes #1", number=7, title="Result"),
                        "issues/1": dict(state="closed", state_reason="completed"),
                        "git/commits/head": {"tree": {"sha": "tree"}}}[path]

        with patch.object(p, "git", side_effect=["merge", "base", "parent", "tree"] * 3), \
                patch.object(p, "evidence", return_value={"A.lean": ["theorem x"]}), \
                patch.object(p.manager, "valid_gate", side_effect=[None, "patch", "patch"]), \
                patch.object(p.manager, "review_of", side_effect=[("changes", {}),
                              ("approve", {"target_url": "review"})]), \
                patch.object(p.manager, "statuses", return_value=[{"target_url": "gate"}]):
            self.assertEqual(p.classify(GH(), 7, "end")[0], "hold")
            self.assertEqual(p.classify(GH(), 7, "end")[0], "hold")
            status, item = p.classify(GH(), 7, "end")
            self.assertEqual((status, item["issue"], item["review"]), ("count", 1, "review"))

    def test_incomplete(self):
        state = ledger(0)
        with patch.object(p, "git", side_effect=["", "sha", "commit"]), \
                patch.object(p, "pages", side_effect=RuntimeError):
            with self.assertRaises(RuntimeError):
                p.scan(None, state, "new")
        self.assertEqual(state["cursor"], "main")


if __name__ == "__main__":
    unittest.main()
