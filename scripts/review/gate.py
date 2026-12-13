"""Experimental, proof-only slot. Run from a fresh trusted detached target."""
from pathlib import Path
import re
import sys
import subprocess
import audit

FILE = 'Collatz/Family.lean'
HEAD = b'theorem at_one (x : Nat) : stepB 1 x = step x := '
ORIGINAL = HEAD + b'rfl\n'
# Exact reviewed replacements only. No PR text reaches Lean.
PROOFS = [b'by rfl', b'by exact rfl']

def git(*args):
    return subprocess.check_output(['git', '--no-replace-objects', *args], timeout=30)

def approved(before, after):
    if before.count(ORIGINAL) != 1:
        raise ValueError('reviewed theorem missing or ambiguous')
    for proof in PROOFS:
        replacement = HEAD + proof + b'\n'
        if before.replace(ORIGINAL, replacement) == after:
            return replacement
    raise ValueError('unreviewed change')

def compare(base, candidate):
    for ref in (base, candidate):
        if not re.fullmatch('[0-9a-f]{40}', ref) or git('cat-file', '-t', ref) != b'commit\n':
            raise ValueError('expected full commit IDs')
    if git('rev-parse', 'HEAD').decode().strip() != base or git('status', '--porcelain'):
        raise ValueError('trusted checkout mismatch')
    paths = git('diff-tree', '--no-commit-id', '-r', '--no-renames', '--no-ext-diff',
                '--ignore-submodules=none', '--name-only', '-z', base, candidate)
    if paths != FILE.encode() + b'\0':
        raise ValueError('unauthorized tree change')
    for ref in (base, candidate):
        if not git('ls-tree', ref, '--', FILE).startswith(b'100644 blob '):
            raise ValueError('invalid mode')
    before = git('show', base + ':' + FILE)
    if Path(FILE).read_bytes() != before or int(git('cat-file', '-s', candidate + ':' + FILE)) > len(before)+32:
        raise ValueError('unexpected source')
    return approved(before, git('show', candidate + ':' + FILE))

if __name__ == '__main__':
    base, candidate = sys.argv[1:]
    replacement = compare(base, candidate)
    subprocess.run([sys.executable, str(Path(__file__).with_name('audit.py'))], check=True)
    # Reconstruct only from reviewed literals and the exact trusted source.
    # Compile at the original position, without importing the old theorem.
    import tempfile
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / 'Family.lean'
        source.write_bytes(Path(FILE).read_bytes().replace(ORIGINAL, replacement)
                           + b'\n#print axioms Collatz.Family.at_one\n')
        audit.verify(['Collatz.Family.at_one'], audit.run('lake', 'env', 'lean', str(source)))
    print('VERIFIED', base, candidate)
