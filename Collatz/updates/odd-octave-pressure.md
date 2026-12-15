# Octave coding of odd states above a floor

**Paper foundations (PR #158), no Lean.** This note records the coding
layer of the submission and the defect inequality with its floor bound
(see [Defect and floor](#defect-and-floor)), together with the height-sum
frequency bounds (see [Height sum and high dates](#height-sum-and-high-dates))
and the reciprocal-loss bound (see [Reciprocal loss](#reciprocal-loss)).
Their combination with the defect (4) is in [Defect budget](#defect-budget). The setup develops
the folded levels and trimmed windows of rStation paper 210, §§2–5
(manuscript, not replayed). Compare the rotation coding in
[rotation-strip](rotation-strip.md) (#157).

## Setup

Take n consecutive distinct odd states y_i of the accelerated map
y ↦ (3y+1)/2^(v), where v ≥ 1 is the exact 2-adic valuation. Let m be
the minimum. Logs are binary unless marked. Put β = log 3 − 1 = log(3/2),

    e_i = floor(log(y_i/m)),   θ_i = frac(log(y_i/m)),
    δ_i = log(1 + 1/(3y_i)),   b_i = floor(θ_i + β + δ_i).

From log y_(i+1) = log y_i + 1 + β + δ_i − v_i,

    θ_(i+1) = θ_i + β + δ_i − b_i,
    e_(i+1) = e_i + 1 + b_i − v_i.                               (1)

For m large, δ_i < 1 − β, so b_i ∈ {0,1}. Since y ≥ m, every height is
≥ 0, and v_i ≥ 1 gives e_(i+1) ≤ e_i + b_i. So from height h the next
height d ranges over 0..h+b_i, and d determines v_i. Level zero means
y ∈ [m,2m). The phase is a rotation by β with perturbation
δ_i = O(1/m).

## Trimmed windows

Use windows of w = 1 + ceil(log₃ m) consecutive odd states. In a window
that contains a level zero, trim the dates before the first zero and
after the last zero (s dates in all). This leaves L = w − 1 − s retained
steps from a zero to a zero. L = 0 is allowed.

**Start count.** Fix the retained valuation word, with sum V. Then

    2^V y_end = 3^L y_start + B,   B ≥ 0 fixed by the word.         (2)

The exact valuations say 3^L y_start + B ≡ 2^V mod 2^(V+1). Since 3 is
invertible, y_start is fixed mod 2^(V+1). From y_end < 2m and
y_start ≥ m, 2^(V+1) > 3^L y_start/m ≥ 3^L. The start lies in the octave
[m,2m), so the number of starts is at most

    1 + m/3^L ≤ 1 + 3^s,                                          (3)

because 3^(w−1) ≥ m. The states are distinct, so for each trim pair,
distinct windows have distinct retained starts. There are only
polynomially many trim pairs in w. Therefore the number of windows whose
retained word lies in a set S is at most

    poly(w) · Σ_(words in S) (1 + 3^s).

The frequency estimates in the submission come from bounding the
weighted word sums against n windows, with m ≤ n^(D+o(1)) so that
w ≈ log₃ m ≤ (D/ln 3) ln n.

## Phase records

Partition the starting phase into w² equal bins. Over w dates the
actual phase stays within O(w^(−2) + w/m) of the unperturbed rotation
from the left endpoint of its bin. A wrap b_i can be ambiguous only at
dates whose phase lies that close to 0 or to 1 − β. Rotation by the
irrational β has interval discrepancy o(1) uniformly in the starting
phase: translate the test interval and approximate it by a fixed fine
grid. So only o(w) dates are ambiguous. Bins and wrap records therefore
cost exp(o(w)) possibilities. Within one record, a bounded piecewise
smooth cost of phases can be evaluated along one representative
rotation orbit with total error o(w), even when the heights are
arbitrary. The same holds on retained subintervals, by differencing
prefix counts, since short prefixes cost at most their length.

## Defect and floor

Take a shortcut segment with T divisions by two and n odd departures
y_i ≥ m. Assume its endpoint is at least its start (for example, a
primitive cycle lap). Put W = (1/n) Σ m/y_i ≤ 1 and Δ = T ln 2 − n ln 3.
Each odd step multiplies the value by (3 + 1/y_i)/2^(v_i), so

    ln(y_end/y_start) = Σ ln(1 + 1/(3y_i)) − Δ ≥ 0.

If Δ > 0 (automatic on a cycle), then

    0 < Δ ≤ Σ ln(1 + 1/(3y_i)) < nW/(3m) ≤ n/(3m).              (4)

Hence T ln 2 < n(ln 3 + 1/3), so T = O(n).

**Floor bound.** Since Δ = n ln 2 (T/n − log₂3), the factor n cancels:

    0 < T/n − log₂3 < 1/(3m ln 2).

Reduce T/n to p/q with q ≤ n. Finitely many bounded q give
|p/q − log₂3| ≥ c > 0, hence m < 1/(3c ln 2). If D is an irrationality
exponent for log₂3, so that |log₂3 − p/q| ≥ q^(−D−o(1)), then

    m ≤ q^(D+o(1)) ≤ n^(D+o(1)).                                  (5)

These steps are elementary and were checked here.

**External inputs (open).**

* D = 5.116201 comes from the linear-form bound of Bondareva, Luchin and
  Salikhov, as applied in rStation paper 210, §1 (manuscript). This was
  not checked here.
* D = 3 relies on Chudnovsky's Theorem 11.1 (preprint, arXiv 2610.28079).
  Its formalization has not been replayed, so results using D = 3 are
  conditional.

**Comparison.** (4) is Crandall's inequality, and (5) is the
Crandall–Eliahou method already in `Frequency.tall_min`
([Frequency.lean](../Frequency.lean), m ≤ t^16 using Rhin's bound through
`Range.LogBound`); see [LITERATURE](../../obstructions/LITERATURE.md).
Only the input exponent and the segment form (endpoint ≥ start, Δ > 0)
are different. No novelty is claimed.

**Controls.** For the mirror, Δ = Σ ln(1 − 1/(3y_i)) < 0 on a cycle.
The same argument with |Δ| gives (5) with the same exponent. For +5,
Δ < 5n/(3m), which changes only constants. Thus (5) separates no map and
is consistent with the mirror cycles through 5 and 17. It bounds the
minimum by a power of the odd count. It excludes no cycle and says
nothing about escape.

## Height sum and high dates

Call a date high if y_i ≥ 2m, which means e_i ≥ 1, and let H be the
number of high dates among the n states.

**Statement (paper proof).** Let n → ∞ with m ≤ n^(D+o(1)). Then
liminf H/n ≥ 0.0664 for D = 5.116201 and liminf H/n ≥ 0.1464 for D = 3.
The statement has content only when m is large: at most ceil(m/2) odd
integers lie in [m,2m), so H ≥ n − m/2 trivially. This also settles
bounded m.

**Exact sum.** Fix q ∈ (0,1/3) and put A = 1/(1−q), so q = (A−1)/A. For
h ≥ 0 and b ∈ {0,1},

    Σ_{d=0}^{h+b} q^[d>0] A^d = 1 + q·A(A^(h+b) − 1)/(A − 1) = A^(h+b).   (6)

**Weighted paths.** Fix a wrap record (b_i) (see
[Phase records](#phase-records)). Weight each retained height path from
level zero by q for each positive destination, and give it terminal
potential A^(d) ≥ 1. Summing over destinations from the last one back
with (6), the weighted total is at most A^(Σ b_i). Summing the phase
recursion (1) over the L retained steps telescopes:
Σ b_i = βL + Σ δ_i + θ_0 − θ_L = βL + O(1 + L/m). So for each wrap record
the weighted sum over retained words is ≤ A^(βL+o(w)). Here β = log₂(3/2)
and ln is natural.

**Few high dates.** All s trimmed dates are high. If a window has at most
pw high dates and p < 1, then for large w it contains a level zero.
Its retained word has at most pw − s positive destinations, so
1 ≤ q^(−pw) · q^(#positive destinations) · q^s. Since q < 1/3,
1 + 3^s ≤ 2q^(−s). Combine this with (3), the poly(w) trim pairs and the
exp(o(w)) wrap records. The number of such windows is then at most

    exp(w [−β ln(1−q) − p ln q] + o(w)).                            (7)

**Numerics (checked here).** From m ≤ n^(D+o(1)) we get
w ≤ (D/ln 3 + o(1)) ln n. So (7) is o(n) whenever the bracket is below
ln 3/D.

* q = 1/10, p = 0.0664: 0.0616319 + 0.1528917 = 0.2145236, which is
  below ln 3/5.116201 = 0.2147320.
* q = 1/5, p = 0.1464: 0.1305305 + 0.2356217 = 0.3661522, which is below
  ln 3/3 = 0.3662041.

The margins are only about 2·10^(−4) and 5·10^(−5), so a certified
interval evaluation would be worthwhile.

**Sliding.** There are n − w + 1 windows of consecutive dates. All but
o(n) of them have more than pw high dates, and each date lies in at most
w windows. Hence wH ≥ (n − w − o(n)) pw, which gives liminf H/n ≥ p.

**Scope.** Apply this to a primitive cycle lap by repeating the lap.
By (5) such a lap has m ≤ n^(D+o(1)), so at least 6.64% of its odd
states lie above 2m asymptotically, and 14.64% with D = 3. Both bounds
inherit the external inputs listed under (5). Compare the lap fraction
above 3.2m in [rotation-strip](rotation-strip.md) (#157): that threshold
is higher and the fraction smaller. On escape the bound is nontrivial
only for moving segments whose floor grows like a power of their
length. The count uses only the one-sided constraint d ≤ h + b, so the
mirror, +5 and +7 pass at large floor. Their small cycles have bounded m
and are consistent with the statement. Nothing is excluded.

## Reciprocal loss

**Statement (paper proof).** Let n → ∞ with m ≤ n^(3+o(1)), and put
W = (1/n) Σ m/y_i. Then

    limsup W ≤ 1/(2 ln 2) − 0.05715.                               (8)

The growth hypothesis alone suffices for (8). Applying it to cycle laps
through (5) with D = 3 inherits Chudnovsky's preprint input.

**Reduction.** m/y_i = 2^(−e_i−θ_i) = 2^(−θ_i) − c_i with loss
c_i = (1 − 2^(−e_i)) 2^(−θ_i) ≥ 0. Level-zero dates lose nothing, and a
high date loses at least half its folded factor. Apply the rotation
estimate on consecutive w-blocks and discard a short remainder. The
mean of 2^(−θ_i) then tends to ∫₀¹ 2^(−θ) dθ = 1/(2 ln 2). So it
suffices to show that the mean loss has liminf ≥ 0.05715.

**Grouping by wraps.** Group destinations by their incoming wrap b. A
wrap one is paired with the following wrap zero when there is one, and
otherwise stands alone. Two zeros cannot be consecutive since β > 1/2.
An initial unpaired zero is harmless. For a one, the arriving phase x
lies in [0, β + o(1)]. A pair occurs when x < 1 − β, up to o(1) at the
boundary, and the second phase is x + β + o(1). Put u = 2^(−x).

* In a pair, u ≥ 3/4 − o(1) and the second factor is (2/3)u. The pair
  loses at least (u + 2u/3)/2 ≥ 5/8, which is 5/16 per date.
* A single has u ≥ 2^(−β) = 2/3 and loses at least 1/3 > 5/16.

Only boundary dates are left over. So a run of s high dates loses at
least (5/16 − o(1))s − O(1). Weight each date by exp(−4c_i). Since
4·5/16 = 1.25 > ln 3, the two trimmed runs absorb the factor 1 + 3^s
of (3). Windows with small total loss therefore contain a level zero.

**Group weights.** Give the retained path terminal potential A^h with
A = 5/4, and give each transition weight exp(−4c) at its destination.
Fix a group starting at height h. Its total weight times the final
potential, divided by A^h, is at most, up to phase errors exp(o(1)) per
group,

    single   F_s(u) = 1 + A exp(−2u),
    pair     F_p(u) = 1 + exp(−2u)(1 + A exp(−4u/3)).

*Row check for all heights.* Put k = h + 1. At k = 1 the formulas are
exact for ideal phases. For a single, the new term at k ≥ 2 is at most
exp(−2)A^k ≤ (A−1)A^(k−2), since u ≥ 2/3 and
exp(−2)A² ≈ 0.2115 ≤ 0.25. Induction gives the bound A^(k−1) F_s. For a
pair, u ≥ 3/4 and the second height is at most the first, so the new
term is at most exp(−9/4) R_k, where

    R_k = 1 + Σ_{j=1}^k exp(−2(1 − 2^(−j))) A^j.

First, R_2 ≈ 1.8085 < 2. Second, R_k ≤ 2A^(k−2) by induction, because
2/A + A² exp(−7/4) ≈ 1.8715 < 2. Since exp(−9/4)·2 ≈ 0.2108 ≤ A − 1,
the increment is again at most (A−1)A^(k−2). An isolated initial zero
starts and stays at height zero.

**Integral.** Iterating over groups and applying the rotation estimate
gives a total weight of at most exp(wP + o(w)) per wrap record. The
dates with incoming wrap one are those whose arriving phase lies below
β, so

    P = ∫₀^(1−β) ln F_p(2^(−x)) dx + ∫_(1−β)^β ln F_s(2^(−x)) dx
      < 0.0922 + 0.0451 = 0.1373.

*Convexity in x.* Weight the terms of F in proportion to their size, and
put Z = a·2^(−x) for a term ∝ exp(−a 2^(−x)), with Z = 0 for the
constant. Then (ln F)''/(ln 2)² = Var Z − E Z. This is ≥ 0 when every
positive Z is ≥ F, because E Z² ≥ F·E Z and (E Z)² ≤ (1 − 1/F) E Z².
This holds since F_s < 4/3 and F_p < 1.5 on the ranges. Hence two
equal trapezoids per interval give upper bounds. The nodes are
u = (1, 0.86602, 3/4) on [0, 0.41504] and u = (3/4, 0.70710, 2/3) on
[0.41504, 0.58496]. The submission certifies the values with reciprocal
Taylor sums for exp through degree 24 and alternating sums for
ln(1+t) through degree 17.

Checked here in floating point: the trapezoids are ≈ 0.09216 and
≈ 0.04510. The 0.0451 bound has a margin of only about 10^(−6), so
the certified evaluation matters.

**Count.** A window with loss ≤ 0.05715w has weight
≥ exp(−4·0.05715w). So there are at most

    exp(w(0.1373 + 0.2286) + o(w)) = exp(0.3659w + o(w))

such windows. This is o(n), because 0.3659 < ln 3/3 = 0.36620 and
w ≤ (3/ln 3 + o(1)) ln n. Sliding as in
[Height sum and high dates](#height-sum-and-high-dates) proves (8).

**Scope.** On escape, W → 0 for any prefix above a fixed floor, by
distinctness. So (8) has content only on moving segments whose floor
grows like a power of their length, and on cycle laps. It limits the
reciprocal mass available to the defect budget (4). It gives no lower
bound on Δ that is independent of n. The grouping uses only the phase
rotation and nonnegative heights, so the mirror, +5 and +7 pass at
large floor. Nothing is excluded.

## Defect budget

**Statement (paper proof, conditional).** Take shortcut segments as in
[Defect and floor](#defect-and-floor): endpoint ≥ start and Δ > 0, for
example primitive cycle laps. Let n → ∞ with m ≤ n^(3+o(1)). Then

    limsup 6(ln 2) mΔ/n ≤ 1 − 0.1143 ln 2 ≈ 0.92077 < 0.921.         (9)

**Proof.** By (4), Δ < nW/(3m), so 6(ln 2) mΔ/n < 2(ln 2) W. Apply (8):
2 ln 2 · (1/(2 ln 2) − 0.05715) = 1 − 0.1143 ln 2. Checked here.

**Comparison.** The rotation estimate alone gives
limsup W ≤ 1/(2 ln 2), because m/y_i ≤ 2^(−θ_i). That yields
coefficient 1 in (9), and the trivial W ≤ 1 yields 2 ln 2. So the gain
comes entirely from the reciprocal loss 0.05715. Equivalently, since
Δ = n ln 2 (T/n − log₂3),

    T/n − log₂3 ≤ (0.921 + o(1)) / (6 (ln 2)² m).

This improves the constant in the floor bound (5), but not its exponent.

**Inputs.** On a cycle lap the hypothesis m ≤ n^(3+o(1)) is (5) with
D = 3. So (9) for cycles is conditional on Chudnovsky's preprint
(see the external inputs under (5)). With only D = 5.116201, (8) is not
available: its count exponent 0.3659 exceeds ln 3/5.116201 ≈ 0.2147.
(9) also inherits the uncertified quadrature behind (8).

**Scope.** (9) is an upper bound on the defect that a given floor can
absorb. It gives no lower bound on Δ independent of n, so it excludes
no cycle. On escape it applies only to moving segments with Δ > 0,
endpoint ≥ start, and floor growing like a power of their length. It
excludes nothing.

**Controls.** For the mirror on a cycle, Δ < 0 and
|Δ| = −Σ ln(1 − 1/(3y_i)) ≤ (1 + O(1/m)) nW/(3m). Since (8) passes for
the mirror at large floor, the same bound holds for |Δ|. For +5 the
right side of (4) is multiplied by 5. So (9) separates no map, and the
small mirror and +5 cycles have bounded m, which is consistent with it.

## Controls and scope

* For a fixed odd translation (mirror −1, +5, +7) at large floor, (1)
  holds with δ_i = O(1/m), possibly negative. The constant in (2) may be
  negative, but over L ≤ w steps the multiplicative correction is
  1 + O(w/m). This changes (3) by a bounded factor. So the coding
  separates no map.
* The coding is a counting tool for sliding windows. It applies to cycle
  laps and to open paths. On escape it is nontrivial only for moving
  segments whose floor grows with their length. It excludes neither
  cycles nor escape.

## Open obligations

* Write out the uniform discrepancy step and the bound on the
  ambiguous-wrap count, including the w/m drift from the δ_i.
* Reduction to m → ∞. The submission calls bounded m immediate by
  distinctness. Make the argument explicit for the sliding-window
  statements.
* Verify the irrationality-exponent inputs behind (5): D = 5.116201 via
  rStation 210 §1, and D = 3 via Chudnovsky's preprint.
* Certify the two brackets in (7) with interval arithmetic, since the
  margins are small. Make the o(w) terms explicit: the wrap records,
  trim pairs and phase drift.
* Reciprocal loss (8): certify the quadrature P < 0.1373 with interval
  arithmetic. The single-interval margin is about 10^(−6), and the final
  margin 0.36620 − 0.3659 is small. Write out the o(1) phase
  perturbations per group and the boundary dates of the pairing.
* Defect budget (9): this inherits the certification of (8) and the
  D = 3 input for cycle laps. Open question: can the residue restriction
  on each retained word reduce the budget by more than its spacing cost
  (3)?
