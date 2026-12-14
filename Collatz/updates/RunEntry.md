# How long can a stream delay a longest-run window?

[RunEntry.lean](../polymaps/RunEntry.lean) checks a bound for every
binary stream. Start at any one. Select a position if its h-bit window
starts with a nonempty run of ones as long as every run in the window.
Ties count. Each competing run stops at the right boundary, even if
the underlying stream continues with ones.

For h ≥ 3 put q = floor((h−2)/2). The first selection occurs within

    q(h−1) − q(q+1)/2

shifts. At a failed window with k initial ones, a longer run fits
after a zero. Thus k ≤ q and at most h−k−1 shifts reach a strictly
longer initial run. The proof charges each possible failed length
at most once. Lean checks the bound from an arbitrary starting index
and verifies explicit streams whose first selections are at 2 for
h = 4 and 77 for h = 16.

This checks the window argument of [the sparse capture proposal](https://github.com/AnarchoSystems/Collatz/pull/135)
before reserving any code positions. Earlier entry at a reserved
position can only shorten the wait. Ordinary, mirror and +5 parity
streams all qualify. The bound gives no distinction between their
cycles or escape behavior, and concerns this particular selection rule.

## Reproducing the axiom checks

After building, run this standalone audit from the repository root.
The shared audit is append-only and its import header is closed.

```sh
lake env lean --stdin <<'LEAN'
import Collatz.polymaps.RunEntry
#print axioms Collatz.Polymaps.RunEntry.run_pos
#print axioms Collatz.Polymaps.RunEntry.progress
#print axioms Collatz.Polymaps.RunEntry.cost_formula
#print axioms Collatz.Polymaps.RunEntry.entry
#print axioms Collatz.Polymaps.RunEntry.from_zero
#print axioms Collatz.Polymaps.RunEntry.first_four
#print axioms Collatz.Polymaps.RunEntry.first_sixteen
LEAN
```
