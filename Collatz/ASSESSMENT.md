# What the factory now tells us

## The finite F2 result

Read [Fraction.lean](../optional/sieve/Sieve/Fraction.lean) for the audited
Mathlib theorem `SieveProof.fraction`. Its inputs are a positive modulus
M, a unit residue r and a height threshold L. There is one fixed g.
For every R>0 and every lower time bound we get a time t above that bound,
a common odd count a, one translation b ≡ r mod M, and a loss e ≤ t/R.
For **every** prefix of length h = floor(t/8) and weight s, the theorem
provides a duplicate-free nonempty list X of starts satisfying

    binom(t−h, a−s) ≤ 2^e · 5gt · |X|.

Each start is coprime to b, returns at t with that prefix and weight a,
and stays above Lb forever. The primitive condition excludes common
scaling. The return time need not be the least period. Counting orbits
instead of starts loses at most a factor t. Distinct starts give distinct
words by the affine identity since D = 2^t − 3^a > 0.

On paper, let R increase through the positive integers and require t
to exceed the previous time. The loss in bits, including the polynomial
factor and the possible extra t, is o(t). This gives one sequence as in
F2. No dependence of the sieve threshold on c needs to be estimated.
A prescribed rate of growth for c as a function of t would be extra.

**Audit finding.** The previous `entropy_binom` statement omitted bounds
on the existential a. For example, take a=0 and t large enough to have
one slot. No prefix meets its premise. The proof constructed suitable
parameters anyway. The strengthened statements export `Combined.Scale`
and the actual final word weight. `entropy_all` proves feasibility for
all prefixes at c≥14. For the fraction result, take c=12R+48 and
t≥(c+2)². Fixing both bits of each mixed pair and the zero padding
fixes d positions, with 4dR≤t. Both symbols occur often enough that
each fixed bit costs a factor at most 16 by the binomial recurrences.
This direct inequality avoids all entropy asymptotics.

## A converse, and the missing inference

[Scale.lean](Scale.lean) uses Std only. For any odd b, positive return
starts of time t and weight a, and D = 2^t − 3^a > 0,

    |X| ≤ t floor(b a 2^t / (3D)).

The proof charges each odd correction to the endpoint. If every state
before the return is at least m, then 3mC ≤ a 2^t x, and D x = b C.
Thus some state lies below or at the floor in the display. Each small
state and distance to return determines at most one start. Repeated
laps, different prefixes and nonprimitive starts are all allowed.

If 2^t ≤ K D then `Capacity.relative_gap` gives 3|X| ≤ K b a t.
The factory has K = 9L+4 by the left inequality of `Combined.Scale`.
The inequality applies even to another construction with a different
g retaining this relative gap. Combining the two estimates forces
exponential b for exponential demand (checked below). Summing
over prefixes counts disjoint starts, and the completion counts sum
to binom(t,a). Hence

    3 binom(t,a) ≤ 2^e · 5gt · K b a t.

The two-sided power window forces a/t → log₃ 2. Thus by the usual
binomial asymptotics the uniform fraction target in this window
requires log₂ b ≥ (H₂(log₃ 2)−o(1))t along the sequence above.
The summed inequality is checked as `SieveProof.tradeoff` in
[Tradeoff.lean](../optional/sieve/Sieve/Tradeoff.lean) (optional Mathlib):
for the factory's own parameters
3·binom(t,a) ≤ 2^loss·5gt·(9L+4)·b·a·t with loss·R ≤ t.
`SieveProof.exponential` adds binom(t,a) ≥ (4/3)^a from 4a ≤ 3t,
so with t ≤ 2a the factory's b exceeds (4/3)^(t/2)·2^(−t/R)/poly(t):
b is exponential in t (checked). Only the sharp exponent
H₂(log₃ 2) is on paper.

Even outside the window, `Capacity.small_translation` accepts
(2^t)^q ≤ K D^(q+1) as an explicit input. This is the shape obtained
from abc on 3^a+D=2^t since the radical divides 6D. It gives

    (3|X|)^(q+1) ≤ K (bat)^(q+1) 2^t.

With arbitrarily large fixed q, this excludes exponential counts
at subexponential b. `Capacity.abc_translation` supplies the gap from
`Diophantine.ABC q B` with K = B·6^(q+1), and optional/oai-abc derives
that hypothesis for every q from the openai/math Lean proof of abc, so
this exclusion no longer rests on an unchecked input. It still permits one ordinary cycle. The same
count estimate allows the two primitive components at b=5. The
positive charge uses the plus sign and positive D. Mirror cycles
have negative signed gap and do not satisfy those premises.

## Research decision

Retire the goal of matching F2 at small b. A proof by contradiction
would need to *force* more witnesses than allowed from one hypothetical
counterexample. Inverse ancestors do not qualify as periodic starts.
Rotations supply at most t starts and repeating a word does not give
new starts. The present bound alone supplies no such amplification.

For a concrete next test, keep b fixed and replace exact returns by
segments whose endpoints differ by a fixed small signed integer d.
The equation becomes D x = b C − 2^t d. A downward miss contributes
positively to the upper bound on x. For an upward miss the charge
bound still applies with endpoint x+d. Given a small intermediate
state, the remaining time and d still recover x. Derive and test a
joint budget for many displacements before trying to force them.
The [near-return obstruction](../obstructions/DETAILS.md#result-3a-use-relative-closeness-and-a-fixed-modulus-to-detect-the-sign)
permits arbitrary connectors and unbounded absolute misses, so it
does not by itself provide these witnesses. Check whether ordinary
convergent orbits or the mirror already exhibit any proposed abundance.

For escape, an infinite injective orbit supplies no exact returns.
A separate starting point is D5 in [QUEUE.md](QUEUE.md). Fast
escape supplies expanding record segments. There D can be negative,
so the capacity proof cannot be applied without new information.
Slow escape remains subject to the [overlap barrier](../obstructions/overlap/JOINT.md).
No proposed frontier theorem has been used as an axiom.

## Joint near-return test

[NearBudget.lean](NearBudget.lean) checks a joint upper bound. Set m=2^k,
y=T^t(x) and a=odds(x,t). Either condition forces a visit below m
within the segment, including both endpoints.

* 3m(2^t−3^a) > (a + 3 max(x−y,0)) 2^t
* m(3^a−2^t) > max(y−x,0) 2^t

In particular an upward segment with contracting multiplier pays
no displacement cost in the first test. For any collection of starts
whose orbits stay at least 8 and never merge at a common time, if
each has some such segment of duration ≤ T then the entire collection
has size at most 3(T+1)(200/101)^k. This covers arbitrary observation
times on one escaping trajectory. The second test alone forces x<m.
The first uses the positive correction estimate.

The hoped-for supply from an inverse tree has a precise limitation.
By depth_cap, ancestors arriving at the same target in fewer than U
steps can contribute at most U such starts, regardless of branching.
This closes the direct use of tree width with this bound. A hypothetical
bad component need not supply the required near returns.

## Cycle scope of the window prime counts

Review by Claude Opus, 2026-12-14, of R23 (`minimum_support`), R25
(`minimum_count`) and R26 (`dyadic_minimum`). The Lean statements match
MOVING.md and each hypothesis is satisfiable. Their cycle cases need a
height condition at the minimum m that grows with the window length N.
For a cycle with t steps, the known Crandall–Eliahou bound caps m. In
Lean this is `Frequency.tall_min`: m ≤ t^16 under `Range.LogBound`
(Rhin), for m ≥ 65536 and t > 2·10^6. So the window must stay short
compared with the period:

| Result | Height condition | Admissible window | Forced distinct primes r |
| --- | --- | --- | --- |
| R26 `dyadic_minimum` | 4^N ≤ m | N ≤ 8 log₂ t | about 2 log₂ t / (log₂ log₂ t + 5) |
| R25 `minimum_count` | 2^N 3^(N²) < m | N ≲ 3.2 √(log₂ t) | about 1.6 √(log₂ t) |
| R23 `minimum_support` (abc) | exclusiveCost B N R < m | N ≲ 1.6 √(log₂ t) | about 0.8 √(log₂ t), product ≥ (R+1)^n |

These figures are informal. They combine the Lean statements with
`tall_min` and drop lower-order terms. Exact values at B = R = 1
(Python, using the largest admissible window):

| t | R26 | R25 | R23 |
| --- | --- | --- | --- |
| 10^11 | 7 | 9 | 3 |
| 10^17 | 7 | 12 | 5 |
| 10^40 | 22 | 18 | 8 |

So for every realistic period R25 forces more primes than R26. R26
wins only asymptotically. At the verified floor m > 2^71 alone, without
using t, the forced counts are 2 (R26) and 3 (R25).

**Consequence.** On a cycle, these window arguments force at most about
log t / log log t distinct primes among t orbit values. A contradiction
along this line would need an upper bound of that order on the prime
support of a cycle. Neither cycle closure nor any known estimate gives
one. The cycle equation allows every value to bring new primes. A full
lap (N = t) is never admissible, since 4^t > t^16. The cycle cases are
therefore a calibration, not a route to excluding cycles. The escape
versions (`escape_supply`, `escape_count`, `dyadic_escape`) have no
such cap, because escaping orbits pass every height threshold. They
still give only O(N) primes per window of length N, and no upper bound
is known to contradict that. R27, Ω(k) primes in a pure odd run, is
an escape-side question and is not affected by this cap.
