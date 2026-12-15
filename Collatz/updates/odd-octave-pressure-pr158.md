> Original paper from [PR #158](https://github.com/AnarchoSystems/Collatz/pull/158). See the [edited research note](odd-octave-pressure.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# Odd heights, a geometric sum and the cost of cycle closure

15 December 2026. Paper proof. How close can the odd states of a
hypothetical long cycle stay to their floor? This develops the folded
levels and trimmed windows of [Odd heights of positive Collatz cycles,
§§2–5](https://rstation.ai/problems/collatz/papers/210/v1).
The improvement comes from summing over the allowed **ordered** height
transitions, then weighting them by the actual loss of reciprocal mass.

## Results

Consider n consecutive distinct odd states y_i under the accelerated
positive Collatz map, with minimum m. Put

    H = # {i : y_i ≥ 2m},    W = (1/n) ∑ m/y_i.

For any sequence of these lists with n tending to infinity and
m ≤ n^(D+o(1)), the following hold (natural logs except where marked).

* For D = 5.116201, liminf H/n ≥ 0.0664.
* For D = 3, liminf H/n ≥ 0.1464 and limsup W ≤ 1/(2 ln 2) − 0.05715.

No approximation theorem is needed under the stated growth hypotheses.
These are sliding-window results. They apply also to odd departures on
open paths. In particular at any fixed floor on an escaping orbit,
a prefix has W tending to zero by distinctness. The nontrivial use for
escape is on moving segments whose floor grows with their length.

For a primitive cycle let T be the shortcut period, counting divisions
by two, and n its odd count. More generally consider a shortcut segment
with these counts, distinct odd departures, endpoint at least its start
and positive defect Δ = T ln 2 − n ln 3. Then

    0 < Δ ≤ ∑ ln(1 + 1/(3y_i)) < n W/(3m).

Thus T = O(n). An irrationality exponent upper bound D for log₂ 3
implies m ≤ n^(D+o(1)), by applying it to T/n, reducing if necessary
(bounded reduced denominators cannot approximate the irrational).
The first value of D uses the linear form bound of
[Bondareva, Luchin and Salikhov, as applied in §1 here](https://rstation.ai/problems/collatz/papers/210/v1).
The second uses [Chudnovsky, Theorem 11.1](https://arxiv.org/pdf/2610.28079#page=36)
as an external preprint input. Its formalization has not been replayed
here. Under that input,

    limsup 6(ln 2) m Δ/n ≤ 1 − 0.1143 ln 2 < 0.921.

This limits how much logarithmic defect a given floor can absorb.
It gives no positive lower bound independent of n on the required
defect. Neither cycles nor escape are excluded.

## Coding windows

Write β = log₂(3/2), e_i = floor(log₂(y_i/m)) and θ_i the fractional
part. With v_i the number of divisions to the next odd state,

    θ_{i+1} = θ_i + β + δ_i − b_i,
    e_{i+1} = e_i + 1 + b_i − v_i,
    δ_i = log₂(1 + 1/(3y_i)),    b_i = floor(θ_i + β + δ_i).

Take m tending to infinity. Bounded m is immediate by distinctness.
Here b_i is zero or one, and from height h the next height d can
range from zero through h+b_i. Its choice determines v_i.

Use windows of w = 1 + ceil(log₃ m) odd states. In each window trim
the positive levels before the first and after the last zero, s dates
in all. The retained L = w−1−s steps run between level zeros.
A fixed retained valuation word costs at most 1 + 3^s possible
starts. Indeed for V the sum of those valuations,

    2^V y_end = 3^L y_start + B,    B ≥ 0

with B fixed. Oddness of the end determines the start modulo 2^(V+1),
which exceeds 3^L since y_end < 2m. The starting octave has length m.
For each fixed trim pair, distinct windows give distinct retained starts.
This also covers L = 0.

For precision about the uniformity of the coding, partition the starting
phase into w² equal bins. Over w dates the phase is within
O(w^(-2) + w/m) on the circle of the corresponding rotation from the
bin's left endpoint. Only o(w) dates are close enough to 0 or 1−β
to leave a wrap ambiguous. Indeed rotation by irrational β has uniform
interval discrepancy o(1) over arbitrary starting phases, by translating
the test interval and approximating with a fixed fine grid. Thus bins
and wrap records cost exp(o(w)) possibilities. Within each record,
phase-dependent bounded piecewise smooth costs below may be evaluated
at one representative orbit with total error o(w), even for arbitrary
levels, because the factors 1−2^(−e) are bounded. The same discrepancy
argument works on retained subintervals with additive o(w) error,
by differencing prefix counts (short prefixes cost their length).

## Exact height sum

Put q in (0,1/3), A = 1/(1−q). For either wrap b,

    ∑_{d=0}^{h+b} q^[d>0] A^d = A^(h+b).

Thus for fixed wrap record, paths from zero weighted by q per positive
destination have total weight at most A^(βL+o(w)), by iteration with
terminal weight A^d ≥ 1 and telescoping the phases. Each trimmed date
contributes q, covering the factor 3^s above. For windows with ≤ pw
high dates, there is at least one zero, and their count is at most

    exp(w [−β ln(1−q) − p ln q] + o(w)).

Here the polynomial number of trim pairs is absorbed in the error.
Whenever the bracket is below ln(3)/D, this is o(n). With q = 1/10,
p = 0.0664 the bracket is below 0.21453. With q = 1/5, p = 0.1464
it is below 0.36616. Both comparisons are strict for the respective D.
All but o(n) windows therefore have more than pw highs, and each
date is counted at most w times. This proves the two frequency bounds.

## Reciprocal loss

Set c_i = (1−2^(−e_i)) 2^(−θ_i). The mean folded weight 2^(−θ_i)
tends to 1/(2 ln 2) by the same rotation estimate on consecutive
w-blocks, discarding a short remainder. It suffices to show mean
loss at least 0.05715 in the limit inferior.

Group destinations by their incoming wrap. A one is paired with the
following zero if present, otherwise it stands alone. Zeros cannot be
consecutive since β > 1/2. An initial unpaired zero is harmless.
For a one the arriving phase x lies in [0,β+o(1)], with a pair when
x < 1−β up to o(1) at the boundary. In a pair the second phase is
x+β+o(1). Uniformly on any run of s high dates the loss is at least

    (5/16 − o(1))s − O(1).

Indeed a complete pair has first reciprocal factor u = 2^(−x) at
least 3/4 up to o(1), and second factor (2/3)u up to o(1).
Each loses at least half its factor. A single one loses at least
1/3 up to o(1). Only boundary dates can be left over. Thus windows
with small total loss contain zeros, and the two trimmed runs weighted
by exp(−4∑c_i) absorb 3^s since 4·5/16 > ln 3.

For the retained path take terminal potential A^h with A = 5/4.
Each transition carries exp(−4c) at its destination. For a group
starting at height h the sum of these weights times the final potential,
divided by A^h, is bounded up to vanishing phase errors by

    single    F_s(u) = 1 + A exp(−2u),
    pair      F_p(u) = 1 + exp(−2u)(1 + A exp(−4u/3)).

Here is a row check including arbitrarily large heights. Put k = h+1.
At k = 1 the formulas are exact for the ideal phases. For a single
the new term at k ≥ 2 is at most exp(−2) A^k since u ≥ 2/3.
It is ≤ (A−1) A^(k−2), so induction bounds the sum by A^(k−1) F_s.
For a pair the new term is at most exp(−9/4) R_k, where

    R_k = 1 + ∑_{j=1}^k exp(−2(1−2^(−j))) A^j.

This uses u ≥ 3/4 and the second height at most the first.
R_2 < 2 and R_k/A^(k−2) ≤ 2 by induction since
2/A + A² exp(−7/4) < 2. Hence this increment too is at most
(A−1) A^(k−2). An isolated initial zero starts at height zero
and must stay there. These estimates tolerate o(1) perturbations
of the phases at multiplicative cost exp(o(1)) per group.

Iteration and the rotation estimate give total weight at most
exp(w P + o(w)), with a contribution per date

    P = ∫₀^{1−β} ln F_p(2^(−x)) dx + ∫_{1−β}^β ln F_s(2^(−x)) dx
      < 0.0922 + 0.0451 = 0.1373.

Indeed the dates with incoming wrap one are exactly the arriving phases
below β away from a shrinking boundary, so integration uses ordinary
Lebesgue measure without further normalization. For a reproducible upper
bound use two equal trapezoids per interval. Convexity follows from
a variance calculation. With weights proportional to the terms
in F, put Z = a·2^(−x) for a term proportional to exp(−a·2^(−x)),
including zero for the constant. The second
derivative divided by (ln 2)² is Var(Z) − E Z. This is nonnegative
if min positive Z ≥ F, since E Z² ≥ F E Z and
(E Z)² ≤ (1−1/F) E Z² by Cauchy. For singles F ≤ 1+1.25 exp(−4/3)
< 4/3 and for pairs F ≤ 1+exp(−1.5)(1+1.25 exp(−1)) < 1.5.
For the trapezoids the three u values in each interval can be rounded
down to (1,0.86602,3/4) and (3/4,0.70710,2/3), respectively.
The lengths are below 0.41504 and 0.16994. Upper bounds follow by
replacing exp(−z) by the reciprocal Taylor sum for exp(z) through
degree 24 and ln(1+t) by its alternating sum through degree 17.

The count of windows with loss ≤ 0.05715 w is at most

    exp(w (0.1373 + 4·0.05715) + o(w)) = o(n)

for D = 3 since 0.3659 < ln(3)/3. Sliding as before proves the claim.

## Scope and controls

The height sum needs only the one-sided transition constraint. For
fixed odd translations −1, +5 or +7 in place of +1 the large-floor
rotation and counting estimates survive. The affine constant may be
negative for the mirror, but over L steps the multiplicative correction
is 1+O(w/m), changing the spacing cost by a bounded factor. The mirror
reverses the sign of cycle defect, and +5 multiplies the first-order
correction by five. The positive unit translation enters the displayed
defect budget exactly. These controls admit small cycles, consistent
with the asymptotic statements. Can the residue restriction on each
word exploit more than its spacing to reduce the remaining budget?
