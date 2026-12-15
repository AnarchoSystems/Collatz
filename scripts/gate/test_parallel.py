"""Local wave tests, fake GitHub and model artifacts only."""
import sys
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
sys.path.insert(0,str(Path(__file__).parent))
import test_desk as fixtures
import desk
import admission as gate
import packages


class Parallel(unittest.TestCase):
    setUp=fixtures.DeskTest.setUp
    add=fixtures.DeskTest.add
    discover=fixtures.DeskTest.discover
    answer=fixtures.DeskTest.answer

    def wave(self,root):
        def local(repo,pr,main,item):
            return gate.snapshot(repo,item.get("fork",main),gate.meta(pr))
        with patch.object(desk,"evidence",local):
            return desk.plan_wave(self.s,self.repo,self.main,self.v,fixtures.NOW,
                                  self.discover(),"123","tick",root)

    def test_four_isolated_slots_and_missing_vote(self):
        for n in range(152,157):
            self.add(n)
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            matrix=self.wave(root)
            self.assertEqual(len(matrix),8)
            self.assertEqual(len(self.s["usage"]),4)
            self.assertEqual(len({j["sha"] for j in matrix}),4)
            def artifacts(method,path):
                if "/artifacts" in path:
                    return dict(artifacts=[dict(name=f"answer-{e['slot']}-{e['model']}",
                        expired=False,size_in_bytes=128) for e in matrix[1:]])
                return dict(path=".github/workflows/collaboration.yml",run_attempt=1,status="in_progress")
            with patch.object(self.h,"call",artifacts),patch.object(desk,"answers",return_value=fixtures.SAFE):
                desk.collect(self.h,self.s,self.repo,self.v,fixtures.NOW)
                desk.collect(self.h,self.s,self.repo,self.v,fixtures.NOW)
                self.assertEqual(len(self.s["workers"]),1)
                self.assertEqual(sum(it["status"]=="ready" for it in self.s["items"].values()),3)
                desk.collect(self.h,self.s,self.repo,self.v,fixtures.NOW+2200)
            self.assertFalse(self.h.writes)
            self.assertFalse(self.s["workers"])
            self.assertEqual(sum(it["status"]=="ready" for it in self.s["items"].values()),3)

    def packet(self,n,path):
        self.path=path
        self.add(n)
        pr=self.h.prs[n]
        key=desk.identity(pr,self.v)
        src=dict(key=key,head=pr["head"]["sha"],author="writer",lean=[],credit=[])
        task=dict(base=self.main,policy=self.v,role="integrate",sources={str(n):src},reads=[],end=0)
        return desk.editor.propose(self.repo,task,self.answer((n,),"accepted")["opus"])

    def test_combined_and_conflicting(self):
        a=self.packet(152,"Collatz/A.md")
        b=self.packet(153,"Collatz/B.md")
        c=desk.rebuild(self.repo,self.main,[a,b])
        self.assertEqual(len(c["decisions"]),2)
        self.assertIn("#152",c["files"][desk.editor.INDEX])
        self.assertIn("#153",c["files"][desk.editor.INDEX])
        b["task"]["reads"]=["Collatz/A.md"]
        with self.assertRaises(gate.Hold):
            desk.rebuild(self.repo,self.main,[a,b])

    def test_transplant_requires_new_screen(self):
        a=self.packet(152,"Collatz/A.md")
        self.r.git("checkout","-qb","newmain",self.main)
        self.r.write("Collatz/Unrelated.md","New result")
        latest=self.r.commit()
        c=desk.rebuild(self.repo,latest,[a])
        self.assertEqual(c["task"]["base"],latest)
        self.assertNotEqual(gate.digest(c),gate.digest(a))
        self.s["checked"][gate.digest(a)]={"verdict":"SAFE"}
        with self.assertRaises(ValueError):
            desk.publish(self.h,self.s,c,fixtures.NOW)
        self.r.write("Collatz/A.md","Conflict")
        with self.assertRaises(gate.Hold):
            desk.rebuild(self.repo,self.r.commit(),[a])

    def test_policy_migration_keeps_prefix_once(self):
        self.add()
        self.discover()
        old=next(iter(self.s["items"].values()))
        old.update(fork=self.main,input="fingerprint",package=dict(units=["unit"],plan=[{},{}],
            votes=[{}],clearance={},results=[dict(obligation="proof",decision=dict(claims=[]))]))
        self.v="changed"
        self.discover()
        self.discover()
        fresh=self.s["items"][desk.identity(self.h.prs[152],self.v)]
        self.assertEqual(len(fresh["package"]["results"]),1)
        self.assertEqual(fresh["package"]["votes"],[])
        self.assertNotIn("clearance",fresh["package"])
        self.assertEqual(len(list(packages.records(self.s))),1)
