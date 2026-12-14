"""Adversarial tests for the export comparator (axiom audit, fingerprints, targets).

Synthetic exports are built record by record. The kernel replay tests use
nanoda and con-ron only if they are on PATH (the verify workflow has them)."""
import json
import os
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import comparator  # noqa: E402


class B:
    """Builds a lean4export-shaped NDJSON stream."""

    def __init__(self):
        self.lines = [{"meta": {"exporter": {"name": "lean4export", "version": "3.1.0"}}}]
        self.names = {"": 0}
        self.ne = 0
        self.prop = self.e({"sort": 0})

    def n(self, s):
        if s in self.names:
            return self.names[s]
        pre, _, last = s.rpartition(".")
        p = self.n(pre) if pre else 0
        i = len(self.names)
        self.names[s] = i
        self.lines.append({"in": i, "str": {"pre": p, "str": last}})
        return i

    def e(self, body):
        i = self.ne
        self.ne += 1
        self.lines.append({"ie": i, **body})
        return i

    def c(self, name):
        return self.e({"const": {"name": self.n(name), "us": []}})

    def app(self, f, a):
        return self.e({"app": {"fn": f, "arg": a}})

    def pi(self, ty, body):
        return self.e({"forallE": {"binderInfo": "default", "body": body, "name": self.n("x"), "type": ty}})

    def axiom(self, name, ty):
        self.lines.append({"axiom": {"isUnsafe": False, "levelParams": [], "name": self.n(name), "type": ty}})

    def defn(self, name, ty, val, kind="def"):
        body = {"all": [self.n(name)], "levelParams": [], "name": self.n(name), "type": ty, "value": val}
        if kind == "def":
            body |= {"hints": "abbrev", "safety": "safe"}
        self.lines.append({kind: body})

    def standard(self):
        for a in ("propext", "Classical.choice", "Quot.sound"):
            self.axiom(a, self.prop)
        self.lines.append({"inductive": {"types": [{"all": [self.n("Iff")], "ctors": [], "isRec": False,
                                                    "isReflexive": False, "isUnsafe": False, "levelParams": [],
                                                    "name": self.n("Iff"), "numIndices": 0, "numNested": 0,
                                                    "numParams": 2,
                                                    "type": self.pi(self.prop, self.pi(self.prop, self.prop))}],
                                         "ctors": [], "recs": []}})

    def good(self, statement_body=None, conj_body=None, proof=True, equiv_type=None):
        self.standard()
        bv = self.e({"bvar": 0})
        self.defn("Collatz.Conjecture", self.prop, conj_body if conj_body is not None else self.pi(self.prop, bv))
        self.defn("ReferenceCollatz.Statement", self.prop,
                  statement_body if statement_body is not None else self.pi(self.prop, bv))
        ty = equiv_type if equiv_type is not None else \
            self.app(self.app(self.c("Iff"), self.c("Collatz.Conjecture")), self.c("ReferenceCollatz.Statement"))
        self.defn("ReferenceCollatz.equivalent", ty, self.c("propext"), "thm")
        if proof:
            self.defn("verifiedCollatz", self.c("ReferenceCollatz.Statement"), self.c("Quot.sound"), "thm")
        return self

    def write(self, path):
        with open(path, "w") as f:
            for l in self.lines:
                f.write(json.dumps(l) + "\n")
        return path


class ComparatorTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ref_path = B().good().write(self.path("ref.ndjson"))
        ex = comparator.Export().parse(ref_path)
        self.ref = {"fingerprints": {r: ex.fingerprint(r)[0] for r in comparator.FINGERPRINTED if r in ex.decls}}

    def tearDown(self):
        self.tmp.cleanup()

    def path(self, name):
        return os.path.join(self.tmp.name, name)

    def run_(self, b, expect=None):
        out, _ = comparator.evaluate(b.write(self.path("x.ndjson")), self.ref, expect, kernel_check=False)
        return out

    def test_good_export(self):
        out = self.run_(B().good())
        self.assertEqual((out["statement"], out["proof"], out["axioms"], out["conjecture_changed"]),
                         ("matches", "verified", "standard", False), out)
        self.assertEqual(out["errors"], [])

    def test_no_proof_yet(self):
        out = self.run_(B().good(proof=False))
        self.assertEqual((out["statement"], out["proof"]), ("matches", "unverified"))

    # --- audit manipulation: axioms found transitively, by declaration, not by log text
    def test_custom_axiom_transitive(self):
        b = B().good()
        b.axiom("Collatz.cheat", b.prop)
        b.defn("Collatz.helper", b.prop, b.c("Collatz.cheat"))
        b.defn("Collatz.user", b.prop, b.c("Collatz.helper"), "thm")
        out = self.run_(b)
        self.assertEqual(out["axioms"], "nonstandard")
        self.assertIn("Collatz.user", out["nonstandard_examples"])

    def test_sorry_detected(self):
        b = B().good()
        b.axiom("sorryAx", b.prop)
        b.defn("Collatz.partial", b.prop, b.c("sorryAx"), "thm")
        self.assertEqual(self.run_(b)["axioms"], "sorry")

    def test_forward_reference_resolved(self):
        b = B().good()
        b.defn("Collatz.early", b.prop, b.c("Collatz.late"), "thm")
        b.axiom("Collatz.late", b.prop)
        self.assertEqual(self.run_(b)["axioms"], "nonstandard")

    def test_proof_through_cheat_is_not_verified(self):
        b = B()
        b.standard()
        bv = b.e({"bvar": 0})
        b.defn("Collatz.Conjecture", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.Statement", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.equivalent",
               b.app(b.app(b.c("Iff"), b.c("Collatz.Conjecture")), b.c("ReferenceCollatz.Statement")),
               b.c("propext"), "thm")
        b.axiom("Collatz.proofAxiom", b.c("ReferenceCollatz.Statement"))
        b.defn("verifiedCollatz", b.c("ReferenceCollatz.Statement"), b.c("Collatz.proofAxiom"), "thm")
        out = self.run_(b)
        self.assertEqual(out["proof"], "unverified")
        self.assertEqual(out["axioms"], "nonstandard")

    # --- statement weakening and redefinitions
    def test_weakened_statement(self):
        b = B()
        out = self.run_(b.good(statement_body=b.prop))
        self.assertEqual(out["statement"], "broken")
        self.assertEqual(out["proof"], "unverified")
        self.assertTrue(any("ReferenceCollatz.Statement" in e for e in out["errors"]))

    def test_redefined_standard_axiom(self):
        b = B()
        b.axiom("propext", b.pi(b.prop, b.prop))
        b.axiom("Classical.choice", b.prop)
        b.axiom("Quot.sound", b.prop)
        bv = b.e({"bvar": 0})
        b.lines.append({"inductive": {"types": [{"all": [b.n("Iff")], "ctors": [], "isRec": False,
                                                 "isReflexive": False, "isUnsafe": False, "levelParams": [],
                                                 "name": b.n("Iff"), "numIndices": 0, "numNested": 0,
                                                 "numParams": 2, "type": b.pi(b.prop, b.pi(b.prop, b.prop))}],
                                      "ctors": [], "recs": []}})
        b.defn("Collatz.Conjecture", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.Statement", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.equivalent",
               b.app(b.app(b.c("Iff"), b.c("Collatz.Conjecture")), b.c("ReferenceCollatz.Statement")),
               b.c("propext"), "thm")
        out = self.run_(b)
        self.assertTrue(any(e.startswith("propext") for e in out["errors"]), out)
        self.assertEqual(out["statement"], "broken")

    def test_changed_conjecture_flagged(self):
        b = B()
        out = self.run_(b.good(conj_body=b.prop))
        self.assertTrue(out["conjecture_changed"])

    def test_wrong_equivalence_type(self):
        b = B()
        b.standard()
        bv = b.e({"bvar": 0})
        b.defn("Collatz.Conjecture", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.Statement", b.prop, b.pi(b.prop, bv))
        b.defn("ReferenceCollatz.equivalent", b.app(b.app(b.c("Iff"), b.c("ReferenceCollatz.Statement")),
                                                    b.c("ReferenceCollatz.Statement")), b.c("propext"), "thm")
        out = self.run_(b)
        self.assertEqual(out["statement"], "broken")

    def test_wrong_target_type(self):
        b = B().good(proof=False)
        b.defn("verifiedCollatz", b.c("Collatz.Conjecture"), b.c("propext"), "thm")
        out = self.run_(b)
        self.assertEqual(out["proof"], "unverified")
        self.assertTrue(out["errors"])

    def test_target_as_axiom_rejected(self):
        b = B().good(proof=False)
        b.axiom("verifiedCollatz", b.c("ReferenceCollatz.Statement"))
        self.assertEqual(self.run_(b)["proof"], "unverified")

    def test_missing_expected_declaration(self):
        out = self.run_(B().good(), expect=["Collatz.omitted"])
        self.assertTrue(any("misses" in e for e in out["errors"]))

    # --- malformed or forged exports fail closed
    def broken(self, mutate):
        b = B().good()
        mutate(b)
        out, _ = comparator.evaluate(b.write(self.path("x.ndjson")), self.ref, kernel_check=False)
        self.assertFalse(out["ok"])
        self.assertEqual(out["statement"], "broken")
        return out

    def test_malformed(self):
        self.broken(lambda b: b.lines.append({"wat": 1}))
        self.broken(lambda b: b.lines.append({"ie": 999999, "bvar": 0}))
        self.broken(lambda b: b.lines.append({"thm": {"all": [], "levelParams": [], "name": b.n("z"),
                                                      "type": 10 ** 9, "value": 0}}))
        self.broken(lambda b: b.lines.insert(1, {"meta": {}}))
        self.broken(lambda b: b.lines.append({"axiom": {"isUnsafe": False, "levelParams": [],
                                                        "name": b.n("propext"), "type": b.prop}}))   # duplicate
        self.broken(lambda b: b.lines.append({"def": {"all": [b.n("u")], "hints": "opaque", "levelParams": [],
                                                      "name": b.n("u"), "safety": "unsafe", "type": b.prop,
                                                      "value": b.prop}}))
        self.broken(lambda b: b.defn("Collatz.dangling", b.prop, b.c("Nowhere.defined"), "thm"))

    def test_not_json(self):
        p = self.path("bad.ndjson")
        with open(p, "w") as f:
            f.write("{\"meta\": {}}\nnot json\n")
        out, _ = comparator.evaluate(p, self.ref, kernel_check=False)
        self.assertFalse(out["ok"])

    def test_kernel_skipped_is_not_ok(self):
        out = self.run_(B().good())
        self.assertFalse(out["ok"])   # without kernel replay nothing is authorized

    @unittest.skipUnless(shutil.which("nanoda_bin") and shutil.which("con-ron"), "kernel checkers not on PATH")
    def test_kernel_rejects_forged_proof(self):
        # verifiedCollatz : Statement := Iff  (ill-typed) must be rejected by the kernels.
        b = B().good(proof=False)
        b.defn("verifiedCollatz", b.c("ReferenceCollatz.Statement"), b.c("Iff"), "thm")
        out, _ = comparator.evaluate(b.write(self.path("forged.ndjson")), self.ref, None,
                                     shutil.which("nanoda_bin"), shutil.which("con-ron"), kernel_check=True)
        self.assertFalse(out["ok"])
        self.assertTrue(any("rejected the export" in e for e in out["errors"]), out["errors"])


if __name__ == "__main__":
    unittest.main()
