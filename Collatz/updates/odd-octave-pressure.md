# Octave coding of odd states above a floor

**Paper foundations (PR #158), no Lean.** This note records the coding
layer of the submission and the defect inequality with its floor bound
(see [Defect and floor](#defect-and-floor)). The height-sum frequency
bounds, the reciprocal-loss estimate and their combination with the
defect are separate scheduled results and are not stated here. The setup develops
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
* The downstream steps (exact height sum, reciprocal-loss weights, and
  their combination with (4)) are not recorded here.
