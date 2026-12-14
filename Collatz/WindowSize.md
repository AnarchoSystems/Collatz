# Size bounds for finite exponential fits

[WindowSize.lean](../optional/sieve/Sieve/WindowSize.lean) works in Std.
Write y_t = run n t for the [shortcut map](Core.lean).
The shared predicate `WindowSize.Tests y H` requires

    y_(i+d)^e y_j^d ≤ (3 y_i)^e (3 y_(j+e))^d

whenever i+d and j+e are at most H. The indices are natural numbers.
`WindowSize.Fit n H` applies these tests to the shortcut trajectory.
On paper any c R^t ≤ y_t ≤ 3 c R^t throughout the window with
positive real c and R implies the tests by cancellation.
The Lean statements use integers only.

## Checked bounds

Suppose n > 2 has k bits, so 2^(k−1) ≤ n < 2^k. If the tests pass
through H ≥ 80k, `sizes` gives k ≥ 11 and at least one of two bounds.

* Through time 4k+10 every value lies in [(k+2)², 2^(k+2)).
* We have k ≥ 17, n ≤ 3 y_s for every s ≤ H and
  (2(15k+14)+1)(3k+2) ≤ n.

In particular this covers H = 2048k. The second bound supplies a
correction budget for comparisons of lengths 3k+2 and 15k+14.
Neither alternative has been ruled out in this module.

### Small starts

If a segment of length t > 0 from X ends at 1, compare it with
the following rt steps. Take the t-th root of the cross test and
use positivity of the final value. This gives X^r ≤ 3^(r+1).
The argument in `small_start` uses three cases.

* At n = 3 take the four steps from 5 at time 1 to 1 at time 5,
  then take r = 4. This contradicts 5^4 > 3^5.
* For 4 ≤ n < 16 a direct kernel check of `smallOK 16 20` gives
  t ≤ 20. With r = 4 the contradiction is 4^4 > 3^5.
* For 16 ≤ n < 1024, `small_1024` gives t ≤ 200. Here r = 1
  suffices, and 2t ≤ 400 ≤ 80k.

### Repeated descent and the two alternatives

The existing `small_65536` certificate guarantees a strict descent
in at most 300 steps from each x with 1 < x < 65536. The proof
recovers the time bound from `dropsW` and uses the two-step return
at 1. Thus for 0 < n < 65536 every interval [s,s+300] includes a
visit at or below n (`revisit`). Induct on s. A witness strictly
after s already works for s+1. A witness at s can be advanced by
between 1 and 300 steps.

A rise by more than three and a drop by more than three violate
one cross test, even when the intervals have different lengths
(`no_drop`). If some y_s > 3n by time 4k+10, a subsequent visit
at or below n within the next 300 steps would give such a drop.
This forces n ≥ 65536 (`rise_size`). The rise also ensures
n ≤ 3 y_t everywhere in the window. The polynomial bound follows
from `budget` by induction from k = 17.

Otherwise y_s ≤ 3n in the prefix. For s > 0 compare the initial
16s steps to the first s steps, possible since 16(4k+10) ≤ 80k
for k ≥ 11. Taking the s-th root gives

    n^15 ≤ 3^17 y_s^16

by positivity at time 16s (`floor_power`). The same bound holds
at s = 0. Induction from 11 gives 3^17 (k+2)^32 < (2^(k−1))^15,
so y_s ≥ (k+2)².

## Scope and controls

The tests use only the sequence of heights. The descent and hit
certificates are specific to the ordinary map. The mirror has the
cycle 5,7,10 and the +5 map has the cycle 5,10. Both stay in [5,10].
`controls` proves that both trajectories from 5 pass the tests
for every horizon, contradicting the small-start conclusion on
those maps. They never reach 1 or drop below 5.

The size bounds are conditional on passing the tests. They exclude
neither general escape nor general nontrivial cycles. The separate
[finite window question](https://github.com/AnarchoSystems/Collatz/issues/39)
asks how parity counts constrain a passing window.
