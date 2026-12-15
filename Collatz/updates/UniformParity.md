# What does a shared parity prefix determine?

[UniformParity.lean](../polymaps/UniformParity.lean) checks both directions
for an arbitrary map G on natural numbers and the shortcut

    T(2n) = n,    T(2n+1) = 3n+c.

The first k+1 parities, including time zero, agree at **every** start
exactly when G(x) and T(x) agree modulo 2^k at every x. When agreement
modulo 2^k is uniform but the next bit fails at x, the first different
parity occurs at time k+1 at that same x. Uniform agreement at all
depths forces equality of maps.

The key is to compare the shorter itineraries from G(x) as well as x.
The checked counterexample alternates 1 and 4 from 1. Its parities
match the ordinary orbit 1, 2, 1, … forever there, yet the first
outputs differ modulo four.

The proof works for every natural c, including the mirror (1), ordinary
shortcut (2) and +5 (4). It gives no separator for cycles or escape
and makes no computational hardness claim.

## Standalone axiom audit

The shared audit is append-only and its import header is closed.
After building, run the following from the repository root.

```sh
lake env lean --stdin <<'LEAN'
import Collatz.polymaps.UniformParity
#print axioms Collatz.Polymaps.UniformParity.step_bits
#print axioms Collatz.Polymaps.UniformParity.shortcut_prefix
#print axioms Collatz.Polymaps.UniformParity.extend_at
#print axioms Collatz.Polymaps.UniformParity.uniform_iff
#print axioms Collatz.Polymaps.UniformParity.next_failure
#print axioms Collatz.Polymaps.UniformParity.all_depths
#print axioms Collatz.Polymaps.UniformParity.single_start
LEAN
```
