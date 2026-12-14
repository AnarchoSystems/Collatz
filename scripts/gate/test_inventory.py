import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test_policy import Repo, SIEVE_ROOT
from inventory import collect, INDEX


class InventoryTest(unittest.TestCase):
    def setUp(self):
        self.repo = Repo()
        self.addCleanup(self.repo.tmp.cleanup)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.directory = Path(tmp.name)

    def collect(self):
        return collect(self.repo.dir + "/.git", self.repo.base, self.repo.commit(), self.directory)

    def test_module(self):
        self.repo.write(INDEX, SIEVE_ROOT + "import Sieve.New\n")
        self.repo.write("optional/sieve/Sieve/New.lean", "theorem ok : True := trivial\n")
        self.assertEqual(self.collect(), 1)
        self.assertEqual((self.directory / "Sieve.New").read_text(), "theorem ok : True := trivial\n")

    def test_no_module(self):
        self.repo.write("FACTS.md", "research")
        self.assertEqual(self.collect(), 0)

    def test_cannot_replace_imports(self):
        self.repo.write(INDEX, "import Sieve.New\n")
        with self.assertRaises(ValueError):
            self.collect()

    def test_cannot_hide_declaration_in_index(self):
        self.repo.write(INDEX, SIEVE_ROOT + "theorem hidden : True := trivial\n")
        with self.assertRaises(ValueError):
            self.collect()

    def test_protected(self):
        self.repo.write("scripts/gate/ListDecls.lean", "def fake := 1")
        with self.assertRaises(ValueError):
            self.collect()

    def test_import_must_be_present_on_base(self):
        from inventory import dependencies
        root = Path(self.repo.dir)
        self.assertEqual(dependencies("Sieve.Next", ["Mathlib", "Collatz.Core"], root), ["+Collatz.Core"])
        for name in ("Collatz.Unknown", "Collatz.Core:exe", "Lean", "Sieve", "Collatz.Core"):
            with self.assertRaises(ValueError):
                dependencies("Collatz.Core", [name], root)

    def test_multi_module_fails_closed(self):
        from inventory import inventory
        self.repo.write("Collatz/A.lean", "theorem ok : True := trivial")
        self.repo.write("Collatz/B.lean", "theorem second : True := trivial")
        with self.assertRaisesRegex(ValueError, "one research module"):
            inventory(self.repo.dir + "/.git", self.repo.base, self.repo.commit())

    def test_alias_denied(self):
        self.repo.write("Collatz/A.B.lean", "theorem hidden : True := trivial")
        with self.assertRaises(ValueError):
            self.collect()
