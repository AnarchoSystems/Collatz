# How many odd steps can lie in long periodic stretches?

**Paper theorem.** Logs are binary, λ = log 3, β = λ − 1. For the
shortcut map T (even x goes to x/2, odd x to (3x+1)/2), write x_t for
the input at time t and A_N for the number of odd inputs before N.

Fix ε > 0 and a finite list of periodic binary sequences, including their
phases. In a prefix [0,N) of an escaping positive orbit, mark **all**
intervals [s,t) whose parity agrees with one of these sequences and whose
number of ones is at least ε log x_t. Count odd dates in the union once,
giving B_N. Then

    limsup B_N / A_N ≤ β/λ = 1 − log₃ 2 < 0.3691.                 (1)

The same upper bound, up to o(1), holds on a circular lap of cycles as
their minima tend to infinity. In particular this covers runs of odd
steps of length comparable to the bit length at their end. It allows
arbitrarily many shorter runs. Neither case assumes a height profile.

## A joint prime-power estimate

Fix a finite set P of odd primes containing 3 and finitely many distinct
rational centers c with common positive odd denominator D (so Dc is
integral). At each date take all the nonzero observations

    z = D(x_t − c)  with z odd.

At the final date N only, also allow a single nonzero even observation
from these centers. For each observation and each p in P count
v_p(z) log p if this is at least ε log x_t, and zero otherwise. Let W
be the sum over dates 0 through N inclusive, primes and centers.
On an escape

    W ≤ β A_N + o(A_N).                                         (2)

The corresponding one-lap estimate uses a half-open lap and no even
exception. For example c = 0 measures large powers dividing odd inputs,
and c = −1 simultaneously measures those dividing even inputs plus one.
This is a fixed-prime counterpart to the radical question in
[Moving](../MOVING.md). It says nothing uniform about growing prime sets.

### Local estimate

Take a window of L ≤ C n steps starting at x with n = log x tending to
infinity, for fixed C. Suppose every observed date has log x_t ≥ δ n
for fixed δ > 0. Indices are local. Write a_t for the prior odd count.
We claim, uniformly,

    W_window ≤ n + β a_L + o(n).                               (3)

Subsets of the dates are allowed. The possible even exception must be
at the very last date L. Put M_t = 2^t / 3^a_t and X = M_t z.

For two observations i,j in time order, gap k and intervening odd count
b, the integer

    F = 2^k z_j − 3^b z_i

is nonzero. Indeed v₂(X) equals its date, or is greater at the exceptional
last observation, and distinct centers at the same date give distinct
values. Also |F| ≤ K(k+1) 3^k by the affine formula. More precisely,

    |F| / 2^k ≤ K(k+1) (3/2)^b.                                (4)

Each additive correction is propagated by a suffix with at most b odd
steps and even steps only contract. The two bounded shifts obey the same
bound. Thus observations counted at the same prime must be Ω(n) steps
apart, since p to the smaller valuation divides F. There are only O(1)
counted observations in total, with constants allowed to depend on all
fixed parameters.

Suppose (3) fails by a fixed positive multiple of n along a sequence.
Pass to a subsequence fixing the list of counted observations, their
order and their counted primes. Diagonalize over rational linear
relations between their X coordinates, so each relation eventually
always or never holds. Work in the rational span of these sequences
modulo eventual equality. For each p the observations counted at p
are independent in this space. In any fixed nontrivial relation the
earliest participating term has uniquely smallest 2-adic valuation for
large n, by the gaps just proved.

Choose a basis H of observations containing those counted at 3. Use
its coordinates as the vector for the rational S-adic Subspace Theorem,
with places infinity, 2 and P. Use H at 2 and 3. At each p ≥ 5 in P
extend the observations counted there to a basis of observations and
use its coordinate forms relative to H. These are fixed rational forms,
independent at each place. Every X is integral at these latter primes.
At infinity use the first member of H and then successive differences
in time order. These too are independent forms.

For the first member at time t, |X| ≤ M_t K(L+1) x (3/2)^a_t by the
same growth estimate as (4). Each subsequent difference is bounded
by M_j times the right side of (4), with j the later date. Multiplying
telescopes the odd counts. The factors M cancel against their norms
at 2 and 3. The 3-basis captures every counted 3-power, and each other
prime basis captures its own powers. The product of all form norms
is therefore at most

    (K(L+1))^dim(H) x (3/2)^a_L 2^(−W_window).

This is exponentially small. The vector has projective height at most
2^O(n) by the time and growth bounds, and is integral outside the chosen
places. Scaling to primitive integers can only decrease this product
by the product formula. The Subspace Theorem gives a fixed nontrivial
rational relation infinitely often, contradicting stabilization and
independence. In dimension one the product is at least one directly.
This proves (3). For the theorem formulation see [Weaver, §2, equation
(1)](https://rstation.ai/problems/collatz/papers/173). Unlike the
[translated correction argument](translates-and-defects.md), no
small-sum lemma is needed here.

### Amortization

Write h_t = log x_t. On a high tail the total variation V of h through
N is at most h₀ + 2N, since each upward step gains at most one. Also
N ≤ 2A_N + h₀ by bounding the odd multiplier by 2. A fixed initial
segment of an escape costs O(1), so the tail can start arbitrarily high.

Fix an integer q ≥ 3. Use boundaries b = 2^j in **log height**, with
j in one residue class modulo q. For each boundary count the variation
of h clipped to [b/2,2b]. Summed over all j this is at most 2V by
overlap of the interiors almost everywhere. Choose a residue class
with total at most 2V/q.

Start in the band [b,2^q b) containing the initial height. Keep the
band until the height leaves [b/2,2·2^q b], then move one band in the
direction of exit. Steps have absolute size at most one, so at high
heights the new height is inside the new unexpanded band. Each switch
across a boundary u charges at least u/2 clipped variation there since
the last switch (or start), and the new height is at most 3u. Thus the
sum of all starting heights is at most h₀ + 12V/q.

Subdivide each stay in band b into chunks of ceil(q·2^q b) dates,
possibly ending with a shorter chunk. Additional starting heights
sum to at most 2(N+1)/q by charging the preceding full chunk.
Now (3) applies within each chunk with fixed constants depending only
on q, since all its heights lie between b/2 and 2·2^q b. Use its last
included date as L relative to its start. At sufficient height the
error is at most the starting height. Thus

    W ≤ β A_N + 2(h₀ + 12V/q + 2(N+1)/q).

First take the long-time limit for fixed q and high enough tail,
then let q grow. This proves (2). For cycles above the same threshold
repeat the lap arbitrarily many times, omitting the terminal date.
Divide by the number of laps and take the same limits. This avoids
any assumption on the ratio of minimum log height to period.

## Reading periodic stretches

Each period of length l with a ones defines a rational point c fixed
by its branch composition, with denominator dividing 2^l − 3^a.
The denominator is odd and prime to 3 (the all-zero point is 0).
Take these points for all phases. Each has the required parity since
its next phase is also 2-integral and the branch numerator must be
even. Along a matching segment the difference from the corresponding
phase is multiplied by 3^b / 2^k over k steps containing b ones.

Extend each marked interval rightward to its first mismatch or N.
At a mismatch t the observation at the predicted phase is odd.
At N, several predictions might remain. Retain the longest interval
ending there, which contains all others ending there. This uses at
most one even exception. At every other common endpoint also keep
only the longest extended interval. The endpoint observation is
nonzero on a high orbit and its 3-valuation is at least the extended
odd count b. Moreover if the original count was r, then

    log x_extended_end ≤ r/ε + b − r

by the one-bit growth bound. Hence (2) with threshold
λ min(ε,1) counts at least λ b there. A finite low prefix on escape
affects only finitely many original starts, each with a finite matching
length. Indeed an infinite match would force the starting value to
equal the rational phase by 2-adic contraction of the inverse branches,
contradicting escape. Summing covers the union and proves (1).

On a high cycle all matches terminate by the same rational-point
argument. Extend on the circular word without a cutoff, keeping a
longest interval per mismatch date modulo the lap. Their projections
cover the marked dates even if a match wraps. The lap estimate applies.

## Scope

The argument works also for a fixed odd translation in place of +1,
including the mirror and +5, on sufficiently high positive orbits.
Only bounded corrections, odd denominators and the same slopes enter.
It gives no sign discrimination. A counterexample could avoid long
periodic stretches entirely. The open question is whether there is a
comparable charge for irregular stretches with no fixed rational phase.
The thresholds here are qualitative. No Lean certificate is claimed.
