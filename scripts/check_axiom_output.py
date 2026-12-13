"""Fail closed unless every printed axiom dependency is a standard Lean axiom."""
import re
import sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
if not matches:
    raise SystemExit("No axiom audit results found")
for name, axioms in matches:
    bad = set(x.strip() for x in axioms.split(",") if x.strip()) - allowed
    if bad:
        raise SystemExit(f"{name}: unexpected axioms {bad}")
print(f"Verified axiom allowlist for {len(matches)} declarations")
