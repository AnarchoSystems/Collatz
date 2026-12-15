# How far must the shortcut orbit travel above its floor?

**PR #157: paper arguments and reported finite computation. No Lean
certificate, and the computations have not been rerun here.** T halves
even inputs and sends odd x to (3x+1)/2. Let m and M be the minimum
and maximum of a nontrivial positive cycle and t its least period.

* **Finite (computation).** If t ≤ 2^257, then M > 5m. This uses no
  logarithmic estimate and no external verification limit.
* **Asymptotic (paper).** For large t, more than 1/1200 of the lap lies
  above 3.2m, using Lagarias's irrationality exponent. Conditional on
  Chudnovsky's quotient theorem (preprint, not replayed here), more than
  1/150 lies above 4m, and liminf M/m ≥ 3^(4/3) as t → ∞. Neither
  statement has an explicit cutoff.
* **Escape (paper).** An injective orbit either has arbitrarily late
  drops by a factor greater than 4, or eventually satisfies y_i > i^3.8.
  No irrationality measure is used.

This sharpens the [range coding](range-tenth.md) by counting the integer
lifts of the rotation by α = log₃ 2. It allows sparse exceptions, as in
[WideVisits](wide-visits.md).

## Two constraints

From any cut x let y_i = T^i(x) and let a_i be the number of earlier odd steps. Then

    log₃(y_i/m) = log₃(x/m) + a_i − iα + E_i,

where E_i = Σ log₃(1+1/(3y_j)) over earlier odd inputs. If all inputs are
at least m, then 0 ≤ E_i ≤ i/(3m ln 3). Closure of the cycle gives

    0 < α − a_t/t < 1/(3m).                                      (1)

A parity word of length n fixes x modulo 2^n.

## Finite exclusion (reported computation)

Assume M ≤ 5m.

* **Small minima.** For 2 ≤ m < 65536, each trajectory drops below m
  within 2048 steps.
* **m < 2^71.** For m ≥ 65536, starting at the minimum, the first 71
  steps satisfy 999/1000 ≤ 3^(a_i)/2^i ≤ 5. The lower bound comes from
  the reciprocal correction bound 1 − i/(3m). A depth-first recurrence
  over (residue mod 2^i, image, 3^(a_i)) keeps only the narrow nodes.
  The two lifts differ by 3^(a_i) in the image. The submission reports
  764411904 leaves at depth 71. Every leaf with r ≥ 65536 leaves [r,5r]
  within 121 steps. A second implementation, using the affine numerator
  and residue −C/A mod 2^71, reportedly agreed on all counts.
* **m ≥ 2^71.** Put H = ceil(log₂ m) ≥ 72, K = 10^9 and
  u_i = 2^i/3^(a_i). Every start on a narrow lap satisfies
  (1−1/K) m max u_i ≤ x ≤ 5m min u_i.
  * For 72 ≤ H ≤ 94, take words of length H−3. Each word allows at most
    1+floor(8(5V−(1−1/K)U)) starts, where U = max u and V = min u. Sum
    with an exact integer recurrence at scale 3^91.
  * For 95 ≤ H ≤ 545, take length H+2. Each word pays at most one start.
    Anchor the word at its minimal u_i and count the left and right arms
    whose ratios lie in [1, 5K/(K−1)]. Then B_H = Σ L_i R_(n−i).
* **Certificate.** Let N = min(B_H, 2^257). For H ≥ 546 use H = 546 and
  N = 2^257. Take Farey neighbours a/b < α < c/d with b,d ≤ N < b+d.
  Then (1) fails if F = 3·2^(H−1)(α_lo − a/b) > 1. Here α_lo and α_hi
  are rigorous bounds from 400 terms of the atanh series for ln 2 and
  ln 3. The reported minima of F are 1.701 at H = 78, 3.378 at H = 100,
  and above 10^10 for H ≥ 546.

An independent implementation or a formal certificate is an open
obligation, especially for the small-height search.

## Asymptotic frequency

Take 3 < R < 9 and w = log₃(R/3). Let ρ be the fraction of the lap
above Rm. If log₂ m ≤ (D+o(1)) log₂ t, then

    (1−ρ)/D ≤ w + h(ρ) + ρ + o(1),                              (2)

where h is the binary entropy function. Proof sketch: take
n = ceil(log₂(Rm))+1 and a random start, and flag the outputs above Rm,
at entropy cost ≤ n h(ρ). For a low start, record a bin of log₃(x/m) of
width 1/n. At an unflagged output a_i has at most two possible values.
Ambiguity occurs only on visits of iα mod 1 to an arc of length w+o(1),
and equidistribution bounds these visits by (w+o(1))n. Pay one bit at
each ambiguous or flagged index. This recovers the parity word and hence
the low start. By (1), an irrationality exponent D for α supplies the
height hypothesis.

* With D = 14.3 (Lagarias, Lemma 2.2(i)), R = 3.2 and ρ = 1/1200, the
  two sides of (2) are about 0.06931 and 0.06987, so (2) fails.
* With D = 3 (Chudnovsky, Theorem 11.1, preprint arXiv 2610.28079), R = 4
  and ρ = 1/150, they are about 0.32631 and 0.33111. This is conditional
  on that input.
* With ρ = 0 the range barrier is 3^(1+1/D).

## Escape

The same code without flags bounds a segment of distinct inputs
confined to [m,Rm] by m^(w+o(1)) steps. No closure is needed.

Suppose on a suffix y_i ≤ 4y_j whenever i ≤ j. Take R = 4.001, so
w < 0.263. Then the tail minimum grows by a factor R/4 within O(m^0.263)
steps. Summing gives i = O(y_i^0.263), so eventually y_i > i^3.8.
Otherwise drops by more than a factor 4 occur arbitrarily late.
[DropGrowth](../DropGrowth.lean) gives the formal tradeoff for drops
bounded by 31/10, with a different growth rate. Both alternatives allow
fast escape and repeated excursions.

## Controls

The mirror reverses (1) and the side of the correction. Its lap through
5 has M = 2m with two odd steps out of three. The +5 lap through 19 has
M = 76 = 4m with three odd steps out of five. Its correction bound gains
a factor 5 and the small-minimum search fails. Only the ordinary trivial
lap 1, 2 is excluded by the search floor. The rotation entropy survives
both translations at large heights, so it cannot by itself settle cycles
or escape.
