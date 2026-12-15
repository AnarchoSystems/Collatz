# Must the same small prime disappear and return within a lap?

15 December 2026. Observe y for odd inputs and y+1 for even inputs.
[TurnReuse](../TurnReuse.lean) proves that in a nontrivial ordinary
shortcut lap starting at its minimum, one of 5, 7, 11 divides two
observations. Immediately after the first occurrence it divides
neither the state nor the state plus one (Reuse.disappears).
The result holds unconditionally through period 2^257 (finite_reuse).
For larger periods reuse takes [LogBound](../Ratio.lean) as a hypothesis.

On any escape starting at x the same repetition occurs among the first
7(5h+74) observations, where h = floor(log₂ x). This applies anew at
every cut. In [TurnDeadline](../TurnDeadline.lean), F hits among t
inputs at least 32, with endpoint y, satisfy

    6^F (t + 2 floor(log₂ y) + 25) ≤ 11^F (5h + 74).

Thus the guaranteed count grows at least logarithmically in time for
fixed x. This estimate uses no bound on the maximum.

**Repeated losses (paper corollary).** If F ≤ 3k for some k ≥ 1, the
deadline gives t ≤ (11/6)^(3k)(5h+74) < 7^k(5h+74), because
(11/6)^3 = 1331/216 < 7. Hence on any escape from x, under the same
floor of 32 used by the deadline, the first t ≥ 7^k(5h+74) observations
contain more than 3k hits. Assign one witnessing prime in {5,7,11} to
each hit. Some prime occurs at least k+1 times, and each occurrence is
followed by its disappearance from the next state and from that state
plus one. The case k = 1 is the repetition above. Even inputs are
observed as y+1, so this does not force recurrent divisibility of
unshifted orbit values. It has no cycle content and excludes no escape.
[PrimeReturns](../PrimeReturns.lean) states this in Lean (pending
verification). `escape_many_hits` gives 3k < F whenever
7^k(5h+74) ≤ t, for every natural k including k = 0. The strict
slack comes from the additive 25 in the deadline. `escape_prime_returns`
counts shifted observations divisible by p (`primeVisits`) and gives
some p in {5,7,11} with more than k of them. The prime may depend on k.

## Accounting for long odd runs

The [earlier budget](../TurnHits.lean) now charges a streak of odd
inputs with 77 dividing the input plus one only when the streak ends.
An intervening hit at 5 no longer charges a partial streak. For a
positive terminal streak of length s, 77·3^s divides y+1. Hence
60+19s ≤ 12 floor(log₂ y). Combining this with the [height
estimate](../SmallHits.lean) bounds the cost of the next hit.
The allowance 5h+74+40F plus four times the total length of completed
streaks increases by a factor at most 11/6 per hit.

With no repeated prime there are at most three hits and at most one
completed positive streak, since its endpoint uses 7 and 11. The
return to a minimum ends with an even step. The budget then gives
6t ≤ 25h+1450 (short), incompatible with the certified minimum bounds
and the 485-step lower bound in the ranges above.

Direct iteration gives only 5, 7, 11 in order on the mirror lap from
5. The +5 lap from 19 has consecutive hits at 7 on 49 and 76+1,
violating disappearance. The ordinary +1 translation enters both
the modular potential and disappearance. The mirror lap from 17
does allow separated hits at 5. The conclusion permits cycles and
escape. Can such repeated primes force a larger common divisor
across separated blocks?
