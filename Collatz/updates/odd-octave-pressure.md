# Octave coding of odd states above a floor

**Paper foundations (PR #158), no Lean.** This note records only the
coding layer of the submission. The height-sum frequency bounds, the
reciprocal-loss estimate and the cycle defect inequality built on it are
separate scheduled results and are not stated here. The setup develops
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
* The downstream steps (exact height sum, reciprocal-loss weights, defect
  bound with external irrationality-exponent inputs) are not recorded
  here.
