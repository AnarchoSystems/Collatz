"""Inert synthetic kernel records. Actual kernel replay is independently mandatory."""
import os
import sys
import tempfile
import unittest

sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import comparator
import contributors
import desk
import preservation
import report
from test_comparator import B
from test_desk import Hub


class Preservation(unittest.TestCase):
    def export(self,changed=False,extra=False,hole=None,bridge=None):
        b=B()
        b.defn("Predicate",b.prop,b.pi(b.prop,b.prop) if changed else b.prop)
        t=b.c("Predicate")
        if hole:
            b.axiom(hole,b.prop)
        b.defn("Claim",b.pi(b.prop,t) if extra else t,b.c(hole) if hole else b.prop,"thm")
        if bridge:
            b.defn("Wrapper",t,b.app(b.c("Claim"),b.prop) if bridge=="use" else b.prop,"thm")
        with tempfile.TemporaryDirectory() as d:
            return comparator.Export().parse(b.write(d+"/e"))

    def compare(self,claims=None,**args):
        if claims is None:
            claims=[dict(original="Claim",canonical="Claim",bridge="Wrapper" if args.get("bridge") else "")]
        return preservation.compare(self.export(),self.export(**args),claims,["Claim"],False)

    def test_exact_or_direct_application(self):
        self.assertEqual(self.compare(),1)
        self.assertEqual(self.compare(extra=True,bridge="use"),1)

    def test_changed_hypotheses_or_definitions(self):
        for args in [dict(changed=True),dict(extra=True),dict(bridge="unused"),
                     dict(changed=True,bridge="use"),dict(hole="sorryAx"),dict(hole="custom")]:
            with self.subTest(args=args), self.assertRaises(comparator.ExportError):
                self.compare(**args)

    def test_missing_or_vacuous(self):
        for claims in [[],[dict(original="Other",canonical="Claim",bridge="")],
                       [dict(original="Claim",canonical="Missing",bridge="")]]:
            with self.assertRaises(comparator.ExportError):
                self.compare(claims)
        with self.assertRaises(comparator.ExportError):
            preservation.compare(self.export(),self.export(),[dict(original="Claim",canonical="Claim",bridge="")],
                                 ["Claim","Forgotten"],False)

    def test_missing_preservation_never_certifies(self):
        summary=dict(ok=True,conjecture_changed=False,build="ok",kernel="ok",statement="matches",
                     axioms="standard",proof="unverified")
        self.assertFalse(report.certifiable(dict(summary=summary)))
        for x in (False,-1,None,"passed"):
            self.assertFalse(report.certifiable(dict(summary=dict(summary,preserved=x))))


class Contributors(unittest.TestCase):
    def test_credit(self):
        first=contributors.credit(dict(login="one",id=4),dict(name="First Last",email="one@users.noreply.github.com"))
        second=contributors.credit(dict(login="two",id=9),dict(name="Bad\nName",email="private@example.org"))
        self.assertEqual(first,dict(name="First Last",email="one@users.noreply.github.com"))
        self.assertEqual(second,dict(name="two",email="9+two@users.noreply.github.com"))
        p=dict(task=dict(sources={"2":dict(credit=[second]),"1":dict(credit=[first])}),
               decisions=[dict(number=1,outcome="partial"),dict(number=2,outcome="duplicate")])
        self.assertEqual(contributors.byline(p,"msg"),(first,"msg"))
        p["decisions"][1]["outcome"]="accepted"
        self.assertEqual(contributors.byline(p,"msg"),
                         (first,"msg\n\nCo-authored-by: two <9+two@users.noreply.github.com>"))
        self.assertEqual(contributors.byline(dict(task=dict(sources={})),"daily"),(None,"daily"))

    def test_lost_response_and_transition(self):
        hub=Hub("a")
        state=desk.initial("a",1)
        row=state["items"]["key"]=dict(status="held",number=7,head="a"*40,reason="untrusted content")
        call=hub.call
        def lost(op,path,body=None):
            value=call(op,path,body)
            if op=="POST":
                raise TimeoutError
            return value
        hub.call=lost
        contributors.notify(hub,state)
        self.assertIn("notification_retry",row)
        self.assertNotIn(row["reason"],hub.comments[1]["body"])
        contributors.notify(hub,state)
        self.assertEqual(row["comment"],1)
        row.update(status="partial",commit="b"*40,decision=dict(summary="Bound",omitted="Gap in the converse",
                   paths=["Collatz/Claim.lean"],status="partial-formal",claims=[{}]))
        contributors.notify(hub,state)
        self.assertIn("pending",hub.comments[1]["body"])
        state["verify"][row["commit"]]=dict(passed=dict(verify=99))
        contributors.notify(hub,state)
        contributors.notify(hub,state)
        self.assertEqual(len(hub.comments),1)
        for word in ("Bound","Gap","preservation passed","Collatz/Claim.lean","b"*40):
            self.assertIn(word,hub.comments[1]["body"])

    def test_untrusted_marker_and_duplicate(self):
        hub=Hub("a")
        state=desk.initial("a",1)
        hub.comments[1]=dict(id=1,user=dict(login="other"),body="<!-- research-receipt-key -->")
        state["items"]["key"]=dict(status="duplicate",number=8,head="a"*40,base="b"*40,
                                    decision=dict(summary="Already known",paths=["Collatz/Other.md"]))
        contributors.notify(hub,state)
        self.assertIn("/blob/"+"b"*40+"/Collatz/Other.md",hub.comments[2]["body"])
