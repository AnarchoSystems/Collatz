import os
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recovery as r
from test_manager import FakeGH, MAIN, HEAD, OTHER, manager


class Recovery(unittest.TestCase):
    def setUp(self):
        self.gh = FakeGH()
        self.p = self.gh.pulls[7]
        self.p['head'].update(repo={'full_name': 'fork/Collatz'}, ref='recovery/pr-12')

    def test_conflict_and_reserved_upstream(self):
        self.p['mergeable_state'] = 'dirty'
        self.assertEqual(r.reason(self.gh, self.p), 'merge conflict')
        self.assertFalse(r.is_child(self.gh, self.p))
        self.p['head']['repo']['full_name'] = self.gh.repo
        self.assertTrue(r.is_child(self.gh, self.p))
        r.prepare(self.gh)
        self.assertEqual(self.gh.posted[-1], ('PATCH', 'pulls/7', {'state': 'closed'}))
        self.assertFalse(self.gh.merged())

    def test_owner_hold(self):
        self.p['labels'] = [{'name': 'hold'}]
        self.assertFalse(r.eligible(self.gh, self.p))
        r.finish(self.gh, self.p, 'test')
        self.assertFalse(self.gh.posted)

    def test_changed_head(self):
        stale = dict(self.p, head={'sha': OTHER})
        r.finish(self.gh, stale, 'test')
        self.assertFalse(self.gh.posted)

    def test_substantive_and_cancelled(self):
        title = f'verify pr=7 head={HEAD} base={MAIN}'
        url = self.gh.add_run(manager.VERIFY_WF, title, conclusion='failure')
        self.gh.add_status(HEAD, 'gate', 'failure', 'does not build', url)
        self.assertEqual(r.reason(self.gh, self.p), 'does not build')
        self.gh.runs[self.gh.next_run]['conclusion'] = 'cancelled'
        self.assertIsNone(r.reason(self.gh, self.p))

    def test_review(self):
        self.gh.verified()
        self.gh.approved(verdict='changes')
        self.assertEqual(r.reason(self.gh, self.p), 'review requested changes')

    def test_incomplete_allows_update(self):
        self.gh.main = OTHER
        self.gh.add_status(HEAD, 'gate', 'failure', 'the build did not complete', '')
        self.assertIsNone(r.reason(self.gh, self.p))
        self.assertTrue(manager.plan(self.gh)['update'])

    def test_old_checks(self):
        for c in ['cancelled', 'success'] * 4:
            self.gh.add_run(manager.VERIFY_WF, f'verify pr=7 head={HEAD} base={OTHER}',
                            head_sha=OTHER, conclusion=c)
        self.assertTrue(manager.plan(self.gh)['verify'])

    def test_nonunique_or_unrelated_edits(self):
        for path, old in [('FACTS.md', 'a'), ('AGENTS.md', 'b'), ('other.md', 'b')]:
            with self.assertRaises(ValueError):
                r.apply({'FACTS.md': 'aab', 'AGENTS.md': 'b'}, [dict(file=path, old=old, new='c')])
        self.assertEqual(r.apply({'FACTS.md': 'aab'}, [dict(file='FACTS.md', old='b', new='c')]),
                         {'FACTS.md': 'aac'})

    def test_unavailable_model_keeps_pr(self):
        nonce = 'x' + manager.review_key(self.p, '')
        with patch.dict(os.environ, PR='7', HEAD=HEAD, NONCE=nonce, OUTPUT=''), patch.object(r, 'branch', return_value=None):
            with self.assertRaises(SystemExit):
                r.publish(self.gh)
        self.assertEqual(self.gh.posted[-1][2]['context'], 'recovery-dispatch-retry')
        self.assertEqual(self.p['state'], 'open')
