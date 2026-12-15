# A finite obstruction to factor-three exponential fits

[FiniteWindow.lean](../optional/sieve/Sieve/FiniteWindow.lean) checks
the following with Std. Write y_i for the shortcut trajectory from n.
For every 2 < n < 2^k there exist i,j,d,e with i+d,j+e ≤ 80k and

    y_(i+d)^e y_j^d > (3 y_i)^e (3 y_(j+e))^d.

This is `FiniteWindow.witness`. The theorem `large_start` gives the
original 2048k version of #39. On paper, any positive c and R with
c R^i ≤ y_i ≤ 3 c R^i throughout the window give the reverse inequality
by cancellation. The Lean proof works entirely with natural numbers.

## Proof

Use the actual bit length. Assuming all tests pass, [WindowSize.sizes](WindowSize.md)
gives k ≥ 11 and either a floor (k+2)² and ceiling 2^(k+2) (strict)
through 4k+10 or k ≥ 17 with n ≤ 3 y_i throughout and
(2(15k+14)+1)(3k+2) ≤ n. This includes the small-start exclusions.

No repeat can occur in the sample starts. A repeat gives a lap by
`Range.lap`. Reduce extremum times modulo the return time using
`Nat.div_add_mod`, `run_add` and `run_cycle`. Two copies allow a rise
and a drop between the extrema. By `WindowSize.no_drop` the maximum
is at most triple the minimum. Then `Range.narrow` forces minimum 1,
contradicting the first copy's floor.

In a region starting at s use a+2 consecutive row starts below 2^a.
By `Factors.distinct` the parity words of length a are distinct.
`Envelope.imbalance` produces two segments of length d ≤ a with odd
counts at least p+1 and at most p−1, ending by s+2a+1.
Take two regions so every value in the first is at most three times
each in the second. Write b,e,q for the analogous second parameters.

* With the flat bounds use a=b=k+2 at 0 and 2k+5. Order them forward
  if any rise exceeds three, backward otherwise. In the other size
  alternative with no such rise, the ceiling follows from y_i ≤ 3n
  and the floor from the budget, giving the same argument.
* Otherwise use a=3k+2 at 0 and b=15k+14 at 6k+6, in that order.
  `Factors.ahead` uses 3³ ≤ 2⁵ for the rows and 3⁶ ≤ 2¹⁰ for the
  intermediate start below 2^(5k+4). Last start ≤ 21k+21,
  last endpoint ≤ 36k+35. Two copies of a repeat fit by 42k+42.

Apply [LocalEnvelope.ordered](LocalEnvelope.md) to the first high and
second low. Taking equal-length roots supplies its product tests.
Then (p+1)e < qd+e, hence pe < qd. In the opposite comparison,
charge only the first low segment. With floor m there, (2e+1)d ≤ 3m
by the flat bound or by taking m = ceil(n/3) in the rising case.
`Capacity.charge` and `NearReturn.repeat_close` bound the accumulated
correction by a factor two. The cross test against the second high
then gives 3^(qd) ≤ 2·3^(pe), impossible.

## Scope

Every escaping tail must violate a test within its own bit-length
bound. A nontrivial cycle must do the same from every start. Neither
conclusion rules out such behavior. Both the mirror and +5 pass all
tests from 5 by `WindowSize.controls`. The mirror reverses the sign of
the outside corrections in the ordered comparison, as witnessed by
1 and 4 in `LocalEnvelope.controls`. Positive +5 retains that sign
but changes the charge and small-cycle arguments. The small examples
leave both large-start analogues open.
