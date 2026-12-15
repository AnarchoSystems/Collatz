# Does an odd-state table need extra steps?

[The Std proof](../polymaps/OddConjugacy.lean) treats a total map on
nonnegative integers with 2f(n) = aᵣn + bᵣ for r = n mod 2ᵏ, k ≥ 1.
Each aᵣ is positive and odd. A signed bᵣ allows the mirror rule.
The identity with a natural-valued f guarantees integrality after
division and a nonnegative result on the whole class.

Encode n by x = 2n+1. This appends one binary digit for positive n
and sends zero to one. Read r by halving x mod 2ᵏ⁺¹ and rounding down.
On odd inputs the new numerator is

    aᵣx + (2bᵣ + 2 − aᵣ) = 4f(n) + 2.

The translation is odd. Exactly one halving gives the next odd code.
Even inputs halve and play no role on encoded orbits. Thus each source
step costs one step, and every return time, hence the least period,
is preserved. The same identity preserves transient length and escape
on codes. It says nothing about the difficulty of deciding return.

The shortcut cycle through 1 becomes 3 → 5 → 3. The mirror retains
periods 3 and 11 through codes 11 and 35. The +5 cycle through 1 retains
period 3, and a fixed zero becomes a fixed one. This is a reformulation
shared by the controls. It offers no arithmetic separator for the
classical map.

**Conditional motivation, outside Lean.** Under the conjectural
[singleton tag criterion](https://github.com/AnarchoSystems/Collatz/issues/126),
pure return would reduce to failure of a cumulative cost bound at the
encoded tag. A periodic tag itself has zero displacement. Instead lift
a period of length h and multiplier product A from tag s to starts
s + 2^(Nh+k+1). Each step consumes one low bit, leaving enough for
every lookup over Nh steps. At lap j < N the displacement is
A^j 2^((N−j)h+k+1). Its successive ratios use only 2 and multiplier
primes. Summing the binary logarithms of twice these displacements
costs Θ(N²) against a linear horizon plus starting bit length for the
fixed cycle. This informal direction supplies no converse or escape test.

## Reproducing the axiom checks

After building, run this standalone audit from the repository root.
The shared audit is append-only and its import header is closed.

```sh
lake env lean --stdin <<'LEAN'
import Collatz.polymaps.OddConjugacy
#print axioms Collatz.Polymaps.OddConjugacy.lookup_encode
#print axioms Collatz.Polymaps.OddConjugacy.translation_odd
#print axioms Collatz.Polymaps.OddConjugacy.numerator_encode
#print axioms Collatz.Polymaps.OddConjugacy.numerator_mod_four
#print axioms Collatz.Polymaps.OddConjugacy.g_even
#print axioms Collatz.Polymaps.OddConjugacy.g_encode
#print axioms Collatz.Polymaps.OddConjugacy.iterates
#print axioms Collatz.Polymaps.OddConjugacy.returns_iff
#print axioms Collatz.Polymaps.OddConjugacy.least_period_iff
#print axioms Collatz.Polymaps.OddConjugacy.ordinary_cycle
#print axioms Collatz.Polymaps.OddConjugacy.mirror_five_cycle
#print axioms Collatz.Polymaps.OddConjugacy.mirror_seventeen_cycle
#print axioms Collatz.Polymaps.OddConjugacy.plus_five_cycle
#print axioms Collatz.Polymaps.OddConjugacy.shortcut_zero_fixed
LEAN
```
