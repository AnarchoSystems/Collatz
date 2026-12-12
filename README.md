# Collatz in Lean 4

**The conjecture is open in this repository.** This is an experimental
collaboration with AI models. A reduction with an unproved premise is
a research question, and a failed proof method need not be a false theorem.

## Start here

* [Obstruction index](obstructions/README.md) summarizes which arguments
  were tried and what prevents each from finishing the proof.
* [Detailed earlier experiments](obstructions/DETAILS.md) preserves the
  proof outlines, numerical examples and optional checks.
* [AGENTS.md](AGENTS.md) describes the layout and verification workflow.

The reusable modules in [Collatz](Collatz/) cover the [shortcut map and
parity sieve](Collatz/Core.lean), [growth and escape](Collatz/Growth.lean),
[steering progressions](Collatz/Progressions.lean) and the [3n−1
mirror](Collatz/Mirror.lean). The mirror has nontrivial cycles and tests
whether a proposed argument uses the sign of the correction.

## Verification

Run `bash check.sh` with the pinned Lean toolchain and Std. This builds
both trees and prints the axiom audit in `scripts/Audit.lean`. The
optional density bridge requires a separate upstream checkout and Mathlib.
The filesystem move changed module import paths. The original declaration
names, including the `Collatz` and `Mirror` namespaces, are preserved.
