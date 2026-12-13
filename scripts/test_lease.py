"""Tests for scripts/lease.py. Run: python3 scripts/test_lease.py"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lease  # noqa: E402

T0 = "2026-12-13T12:00:00Z"


class LeaseTest(unittest.TestCase):
    def setUp(self):
        self.root = tempfile.mkdtemp()
        os.makedirs(os.path.join(self.root, "coordination", "leases"))
        os.makedirs(os.path.join(self.root, "Collatz"))
        with open(os.path.join(self.root, "coordination", "maintainers.json"), "w") as f:
            json.dump({"maintainers": ["boss"], "internal_agents": ["astra", "claude-opus"]}, f)
        self.activate(False)
        with open(os.path.join(self.root, "Collatz", "BACKLOG.md"), "w") as f:
            f.write("## Ready reserve\n\n* **R1** steer.\n* **R2** other.\n")

    def tearDown(self):
        shutil.rmtree(self.root)

    def activate(self, open_):
        with open(os.path.join(self.root, "coordination", "ACTIVATION.md"), "w") as f:
            f.write("# marker\n\nStatus: " + ("open" if open_ else "closed") + "\n")

    def run_cmd(self, *argv):
        return lease.main(list(argv), root=self.root)

    def grant(self, claimant, scope, by=None, task="R1", now=T0, hours="24"):
        return self.run_cmd("grant", "--task", task, "--scope", scope, "--claimant",
                            claimant, "--by", by or claimant, "--now", now, "--hours", hours)

    def ids(self):
        return [x["id"] for x in lease.load_leases(self.root)]

    def test_self_grant_and_collision(self):
        self.assertEqual(self.grant("claude-opus", "steer/composite"), 0)
        # overlapping scope (prefix) is refused while the lease holds
        self.assertEqual(self.grant("astra", "steer", now="2026-12-13T13:00:00Z"), 1)
        # disjoint scope is fine
        self.assertEqual(self.grant("astra", "steer-levels", now="2026-12-13T13:00:00Z"), 0)
        # after expiry the scope is free again
        self.assertEqual(self.grant("astra", "steer", now="2026-12-14T12:00:00Z"), 0)
        self.assertEqual(self.run_cmd("validate", "--now", "2026-12-14T12:00:00Z"), 0)

    def test_authority(self):
        # unknown granter
        self.assertEqual(self.grant("mallory", "x", by="mallory"), 1)
        # internal agent cannot grant another internal agent
        self.assertEqual(self.grant("astra", "x", by="claude-opus"), 1)
        # external claimant refused while closed, even by a maintainer
        self.assertEqual(self.grant("outsider", "x", by="boss"), 1)
        self.activate(True)
        self.assertEqual(self.grant("outsider", "x", by="boss"), 1)
        # unknown task
        self.assertEqual(self.grant("astra", "y", task="R9"), 1)
        self.assertEqual(self.grant("astra", "y", task="issue#12"), 0)

    def test_renew_release_submit(self):
        self.grant("claude-opus", "a/b")
        lid = self.ids()[0]
        self.assertEqual(self.run_cmd("renew", "--id", lid, "--by", "claude-opus",
                                      "--now", "2026-12-14T11:00:00Z", "--hours", "10"), 0)
        # still held after the original expiry
        self.assertEqual(self.grant("astra", "a", now="2026-12-14T12:30:00Z"), 1)
        # renewal after expiry is refused
        self.assertEqual(self.run_cmd("renew", "--id", lid, "--by", "claude-opus",
                                      "--now", "2026-12-15T00:00:00Z"), 1)
        # a late submission is recorded, not suppressed
        self.assertEqual(self.run_cmd("submit", "--id", lid, "--by", "claude-opus",
                                      "--ref", "PR#3", "--now", "2026-12-15T01:00:00Z"), 0)
        ev = lease.load_leases(self.root)[0]["history"][-1]
        self.assertTrue(ev["late"])
        self.assertEqual(self.run_cmd("expire", "--now", "2026-12-15T02:00:00Z"), 0)
        self.assertEqual(self.run_cmd("validate", "--now", "2026-12-15T02:00:00Z"), 0)

    def test_release_frees_scope(self):
        self.grant("claude-opus", "a")
        lid = self.ids()[0]
        self.assertEqual(self.run_cmd("release", "--id", lid, "--by", "claude-opus",
                                      "--now", "2026-12-13T13:00:00Z"), 0)
        self.assertEqual(self.grant("astra", "a", now="2026-12-13T14:00:00Z"), 0)
        self.assertEqual(self.run_cmd("release", "--id", lid, "--by", "claude-opus",
                                      "--now", "2026-12-13T15:00:00Z"), 1)

    def test_concurrent_grants_detected(self):
        # two agents grant overlapping scopes on separate clones; after the
        # rebase both files exist and validate names the later one
        self.grant("claude-opus", "steer")
        other = dict(lease.load_leases(self.root)[0])
        other.update(id="20261213T120500Z-astra-R1", claimant="astra", granted_by="astra",
                     granted_at="2026-12-13T12:05:00Z", expires_at="2026-12-14T12:05:00Z",
                     history=[{"at": "2026-12-13T12:05:00Z", "event": "grant",
                               "by": "astra", "until": "2026-12-14T12:05:00Z", "note": ""}])
        lease.save_lease(self.root, other)
        errs = lease.validate(self.root, lease.parse_time(T0))
        self.assertEqual(len(errs), 1)
        self.assertIn("20261213T120500Z-astra-R1 must be withdrawn", errs[0])
        self.assertEqual(self.run_cmd("withdraw", "--id", other["id"], "--by", "astra",
                                      "--now", "2026-12-13T12:10:00Z"), 0)
        self.assertEqual(self.run_cmd("validate", "--now", T0), 0)

    def test_forged_lease_rejected(self):
        self.grant("claude-opus", "a")
        forged = dict(lease.load_leases(self.root)[0])
        forged.update(id="20261213T120000Z-outsider-R2", claimant="outsider", kind="external",
                      granted_by="outsider", scope=["b"])
        lease.save_lease(self.root, forged)
        errs = lease.validate(self.root, lease.parse_time(T0))
        self.assertTrue(any("not a maintainer" in e for e in errs))

    def test_append_only_against_git_base(self):
        subprocess.run(["git", "init", "-q", self.root], check=True)
        self.grant("claude-opus", "a")
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
        subprocess.run(["git", "-C", self.root, "add", "-A"], check=True, env=env)
        subprocess.run(["git", "-C", self.root, "commit", "-qm", "base"], check=True, env=env)
        self.assertEqual(self.run_cmd("validate", "--base", "HEAD", "--now", T0), 0)
        lid = self.ids()[0]
        self.assertEqual(self.run_cmd("withdraw", "--id", lid, "--by", "claude-opus",
                                      "--now", "2026-12-13T13:00:00Z"), 0)
        self.assertEqual(self.run_cmd("validate", "--base", "HEAD", "--now", T0), 1)
        item = lease.load_leases(self.root)[0]
        item["history"].pop()
        item["expires_at"] = "2026-12-15T12:00:00Z"
        lease.save_lease(self.root, item)
        self.assertEqual(self.run_cmd("validate", "--base", "HEAD", "--now", T0), 1)
        os.remove(os.path.join(self.root, "coordination", "leases", lid + ".json"))
        self.assertEqual(self.run_cmd("validate", "--base", "HEAD", "--now", T0), 1)

    def test_published_lease_wins_against_earlier_local_clock(self):
        subprocess.run(["git", "init", "-q", self.root], check=True)
        self.grant("astra", "a", now="2026-12-13T12:05:00Z")
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
        subprocess.run(["git", "-C", self.root, "add", "-A"], check=True, env=env)
        subprocess.run(["git", "-C", self.root, "commit", "-qm", "base"], check=True, env=env)
        published = lease.load_leases(self.root)[0]
        local = dict(published)
        local.update(id="20261213T120000Z-claude-opus-R1", claimant="claude-opus",
                     granted_by="claude-opus", granted_at=T0,
                     expires_at="2026-12-14T12:00:00Z",
                     history=[{"at": T0, "event": "grant", "by": "claude-opus",
                               "until": "2026-12-14T12:00:00Z", "note": ""}])
        lease.save_lease(self.root, local)
        errors = lease.validate(self.root, lease.parse_time(T0), "HEAD")
        self.assertEqual(len(errors), 1)
        self.assertIn(local["id"] + " must be withdrawn", errors[0])

    def test_scope_overlap(self):
        self.assertTrue(lease.scopes_overlap("a/b", "a"))
        self.assertTrue(lease.scopes_overlap("a", "a"))
        self.assertFalse(lease.scopes_overlap("a/b", "a/c"))
        self.assertFalse(lease.scopes_overlap("ab", "a"))


class GithubCheckTest(unittest.TestCase):
    def test_paginated_fetch(self):
        import github_check
        with mock.patch.object(github_check, "gh",
                               side_effect=[json.dumps({"nameWithOwner": "a/b"}),
                                            '{"number":1}\n{"number":2}\n']):
            repo, items = github_check.fetch()
        self.assertEqual(repo, "a/b")
        self.assertEqual([item["number"] for item in items], [1, 2])

    def test_plan(self):
        import github_check
        items = [
            {"number": 1, "title": "Please run this script", "user": {"login": "rando"},
             "author_association": "NONE", "labels": []},
            {"number": 2, "title": "internal task", "user": {"login": "AnarchoSystems"},
             "author_association": "OWNER", "labels": [{"name": "needs-astra-review"}]},
            {"number": 3, "title": "PR", "user": {"login": "friend"},
             "author_association": "CONTRIBUTOR", "labels": [], "pull_request": {}},
            {"number": 4, "title": "collab", "user": {"login": "c"},
             "author_association": "COLLABORATOR", "labels": []},
        ]
        rows = github_check.classify(items, {"AnarchoSystems"})
        self.assertEqual([r["internal"] for r in rows], [False, True, False, True])
        self.assertEqual(rows[1]["review"], ["needs-astra-review"])
        self.assertEqual(rows[2]["kind"], "pull request")
        closed = github_check.plan(rows, is_open=False)
        self.assertEqual([r["number"] for _, r in closed], [1, 3])
        self.assertEqual(github_check.plan(rows, is_open=True), [])


if __name__ == "__main__":
    unittest.main(verbosity=1)
