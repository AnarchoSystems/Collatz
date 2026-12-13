"""Run only on a trusted clean checkout with dependencies already staged."""
from pathlib import Path
from collections import Counter
import re
import subprocess
import tempfile

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
RESULT = re.compile(r"'(.+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)")

def verify(expected, output):
    found = []
    for line in output.splitlines():
        match = RESULT.fullmatch(line)
        if match:
            name, deps = match.groups()
            if deps and not set(deps.split(', ')) <= ALLOWED:
                raise ValueError(f"unapproved dependencies for {name}")
            found.append(name)
        elif 'depend' in line and 'axiom' in line:
            raise ValueError('malformed result')
    if not expected or Counter(found) != Counter(expected):
        raise ValueError('incomplete or unexpected audit')
    print(f"Verified {len(expected)} named results")

def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, text=True).stdout

def named(path, *cmd):
    names = re.findall(r'^#print axioms (\S+)$', Path(path).read_text(), re.M)
    verify(names, run(*cmd))

def exhaustive(root, dirs):
    modules = sorted('.'.join(p.relative_to(root).with_suffix('').parts)
                     for d in dirs for p in (root / d).rglob('*.lean'))
    if not modules or any(not re.fullmatch(r'[A-Za-z0-9_.]+', m) for m in modules):
        raise ValueError('invalid module inventory')
    with tempfile.TemporaryDirectory() as work:
        script = Path(work) / 'Check.lean'
        script.write_text(''.join(f'import {m}\n' for m in modules)
                          + Path(__file__).with_name('All.lean').read_text())
        output = run('lake', '--dir', str(root), 'env', 'lean', str(script))
        results = re.findall('^ALL_CHECKED [1-9][0-9]*$', output, re.M)
        if len(results) != 1:
            raise ValueError('missing exhaustive audit')
        print(results[0])

if __name__ == '__main__':
    run('lake', 'build')
    named('scripts/Audit.lean', 'lake', 'env', 'lean', 'scripts/Audit.lean')
    exhaustive(Path('.'), ['Collatz', 'obstructions'])
    run('lake', '--dir', 'optional/sieve', 'build')
    named('optional/sieve/Audit.lean', 'lake', '--dir', 'optional/sieve', 'env', 'lean', 'optional/sieve/Audit.lean')
    ref = 'optional/sieve/Sieve/ReferenceCollatz.lean'
    named(ref, 'lake', '--dir', 'optional/sieve', 'env', 'lean', ref)
    exhaustive(Path('optional/sieve'), ['Sieve'])
