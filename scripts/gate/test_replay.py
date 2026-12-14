"""Integration tests with the repository's pinned Lean on PATH."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

GATE = Path(__file__).resolve().parent


@unittest.skipUnless(shutil.which("lean"), "need pinned Lean")
class ReplayTest(unittest.TestCase):
    def run_source(self, src, ok=False):
        with tempfile.TemporaryDirectory() as d:
            file = Path(d) / "Collatz.Example"
            file.write_text(src)
            out = Path(d) / "result"
            r = subprocess.run(["lean", "--run", GATE / "Inventory.lean", file, file.name,
                                GATE / "syntax.txt", out], capture_output=True, timeout=90, text=True)
            self.assertEqual(r.returncode == 0, ok, r.stdout + r.stderr)
            self.assertEqual(out.exists(), ok)
            if ok:
                return json.loads(out.read_text())
            return r.stderr + r.stdout

    def test_good(self):
        names = self.run_source("namespace Demo\nprivate theorem a (n : Nat) : n=n := by exact Eq.refl n\n"
                                "theorem b (n : Nat) : n=n := a n\nend Demo\n", True)
        self.assertEqual(names, ["_private.Collatz.Example.0.Demo.a", "Demo.b"])

    def test_reject(self):
        for src in ("axiom fake : False", "theorem bad : False := by exact True.intro",
                    "theorem bad : False := by sorry", "run_cmd do pure ()",
                    "theorem bad : True := by run_tac pure ()", "unsafe def bad := 1",
                    "theorem ok : True := True.intro\n#exit\naxiom bad : False"):
            with self.subTest(src=src):
                self.run_source(src)

    def test_explicit_sorry_dependency(self):
        self.assertIn("unexpected axiom sorryAx", self.run_source("theorem bad : False := sorryAx False true"))
