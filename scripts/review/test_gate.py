import unittest
import audit
from pathlib import Path
import tempfile
import subprocess
import os
from gate import compare, FILE
from gate import approved, ORIGINAL

class Gate(unittest.TestCase):
    def test_tree(self):
        def git(*args):
            return subprocess.check_output(['git', *args]).decode().strip()
        def commit():
            git('add', '.')
            git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
                'commit', '-qm', 'fixture')
            return git('rev-parse', 'HEAD')
        start = Path.cwd()
        with tempfile.TemporaryDirectory() as work:
            try:
                os.chdir(work)
                git('init', '-q')
                path = Path(FILE)
                path.parent.mkdir()
                path.write_bytes(ORIGINAL)
                base = commit()
                path.write_bytes(ORIGINAL.replace(b'rfl', b'by rfl'))
                good = commit()
                Path('check.sh').write_text('exit 0')
                bad = commit()
                git('checkout', '-q', '--detach', base)
                compare(base, good)
                with self.assertRaises(ValueError):
                    compare(base, bad)
            finally:
                os.chdir(start)

    def test_source(self):
        before = b'def stepB := 1\n' + ORIGINAL
        after = before.replace(b':= rfl', b':= by rfl')
        approved(before, after)
        for attack in [after.replace(b'by rfl', b'by sorry'),
                       b'axiom unchecked : False\n' + after,
                       after.replace(b'1 x = step x', b'1 x = stepB 1 x'),
                       after.replace(b'(x : Nat)', b'(x : Nat) (h : False)'),
                       after.replace(b':= 1', b':= 0'), b'',
                       after + b'theorem new : True := by trivial\n']:
            with self.assertRaises(ValueError):
                approved(before, attack)

    def test_output(self):
        ok = "'a' depends on axioms: [Classical.choice]"
        audit.verify(['a'], ok)
        for output in ['', ok + '\n' + ok, ok.replace('choice', 'other'),
                       ok.replace('Classical.choice', 'sorryAx'), ok[:-1]]:
            with self.assertRaises(ValueError):
                audit.verify(['a'], output)
        with self.assertRaises(ValueError):
            audit.verify(['a', 'b'], ok)

if __name__ == '__main__':
    unittest.main()
