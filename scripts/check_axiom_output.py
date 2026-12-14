"""Check `#print axioms` output against the standard Lean axioms.

Default: fail closed unless every printed dependency is standard.
--allow-sorry: also accept `sorryAx` (the result is still reported).
--classify: print one of standard | sorry | nonstandard and exit 0
            (exit 1 only if no audit result is found).
Several log files may be given; they are judged together.
"""
import argparse
import re
import sys
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SORRY = "sorryAx"
RESULT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
SORRY_WARNING = re.compile(r"declaration uses '?sorry'?")


def classify(text):
    """Return (status, declarations, offending) for the given audit output."""
    matches = RESULT.findall(text)
    if not matches:
        return None, 0, {}
    status, bad = "standard", {}
    for name, axioms in matches:
        extra = {x.strip() for x in axioms.split(",") if x.strip()} - STANDARD
        if extra - {SORRY}:
            status = "nonstandard"
            bad[name] = sorted(extra)
        elif extra and status == "standard":
            status = "sorry"
            bad[name] = sorted(extra)
        elif extra:
            bad[name] = sorted(extra)
    if status == "standard" and SORRY_WARNING.search(text):
        status = "sorry"
    return status, len(matches), bad


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("logs", nargs="+", type=Path)
    p.add_argument("--allow-sorry", action="store_true")
    p.add_argument("--classify", action="store_true")
    args = p.parse_args(argv)
    text = "\n".join(path.read_text(errors="replace") for path in args.logs)
    status, count, bad = classify(text)
    if status is None:
        raise SystemExit("No axiom audit results found")
    if args.classify:
        print(status)
        for name, axioms in sorted(bad.items()):
            print(f"  {name}: {', '.join(axioms)}", file=sys.stderr)
        return 0
    if status == "nonstandard" or (status == "sorry" and not args.allow_sorry):
        for name, axioms in sorted(bad.items()):
            print(f"{name}: unexpected axioms {set(axioms)}", file=sys.stderr)
        raise SystemExit(f"axiom audit: {status}")
    note = " (uses sorry)" if status == "sorry" else ""
    print(f"Verified axiom allowlist for {count} declarations{note}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
