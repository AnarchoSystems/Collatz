# How often can unrelated stretches of an orbit copy each other?

**Paper theorem (PR #170), qualitative.** There is no Lean certificate. The
proof uses (D) of [DistinctCorrections](../Shared/DistinctCorrections.md)
(#163). Logs are binary, λ = log 3, β = λ − 1 and h_i = log(x_i + 1).

## Statement

Fix ε, R > 0 and an integer b ≥ 0. Dates i ≠ j are *neighbors* if
Σ_{min ≤ t < max} 1/h_t ≤ R, so that on a level stretch of H-bit inputs the
radius is about RH steps. Call i *matched* if some neighbor j of the same
parity differs from i in at most b of the next ceil(ε h_i) parity bits.
Partners, patterns and mismatch positions may vary at every date. In the
first N dates of an escaping orbit, let A count odd dates, M matched dates
and J matched odd dates. Then

    M + βJ ≤ 2βA + o(A).                                          (1)

If only earlier partners are allowed, the factor 2 becomes 1. Both bounds
also hold on a lap of a cycle as its minimum tends to infinity. So
asymptotically at least 2 log₃ 2 − 1 = 0.26185… of odd dates have no match,
and at least log₃ 2 have no earlier match. For b = 0 this says the low
ceil(ε h_i) binary digits are unique among neighbors, because equal k-bit
parity words are equivalent to congruence mod 2^k.

## Copy lemma

Give each zero weight 1 and each one weight λ. Suppose a bounded number of
disjoint target intervals in a segment satisfying (D) are copies of earlier
intervals, each ending by the start of its target. Sources may overlap and
may themselves contain copies. Let F be the remaining positions. Then

    weight(targets) ≤ log x + β·(odd count) + o(n).               (3)

To see this, trace each target back to leaves in F. Depth and branching are
bounded. Cut F at all leaf endpoints, so every piece is either an atom of F
or a copy of one. By DistinctCorrections, (D) costs ≤ weight(F) + O(log n).

## Approximate partners in a window

Cover the marked starts (those with an earlier match within b errors) by at
most C/α disjoint length-k intervals, with k = ceil(αn).

* Remove mismatches. Each of the ≤ b+1 runs equals its translate by the
  lag d.
* Let D be the least multiple of d with D ≥ ρn. Chain the equalities so
  that each chunk of length ≤ D has a source wholly before it.
* Then (3) applies with extra weight λ(C/α)(b + (b+1)ρn), and ρ → 0.

For two-sided partners, starts with no earlier same-parity match within 2b
errors inject into their later witnesses. This at most doubles the bound.

## Random cuts in the clock

Set τ_(i+1) = τ_i + 1/h_i and cut into τ-bins of width Q > R with a uniform
random offset.

* In a chunk all heights lie within a factor c = exp(−2(Q+1)) of its
  initial height n, and its length is ≤ (Q+1)n/c, so (D) applies.
* The expected initial heights sum to ≤ h₀ + 2N/Q. Witnesses lost across a
  boundary have probability ≤ R/Q. End effects cost ≤ 2λk per chunk.
* The matched weight is ≤ fβA + O(h₀ + (1+R)N/Q) with f ∈ {1,2}. Let
  N → ∞ first and then Q → ∞. For cycles, repeat the lap.

## Small-sum input of #163

The submission sketches a derivation of the small-sum estimate (3) in
[translates-and-defects](translates-and-defects.md):

* On the stabilized subsequence, a recurring vanishing relation has a fixed
  minimal vanishing subsum. Nondegenerate S-unit finiteness then forces a
  fixed ratio of monomials infinitely often, which is excluded.
* For an exponentially small sum, replace the largest coordinate at ∞ by the
  sum and use the forms at 2 and 3. The product formula and the Subspace
  Theorem give a recurring hyperplane, a contradiction.

The sketch follows rStation paper 173, §§2 and 5 (manuscript). It is
recorded here but has not been checked, so the input remains open.

## Scope and open gap

* **Controls.** For the mirror and +5, the slopes, the parity congruence
  and the clock bounds persist at high inputs, and corrections gain a fixed
  factor. There is no sign discriminator.
* **Cycles and escape.** The theorem permits trajectories with few
  matches. The missing step is a mechanism forcing enough recurrence, or a
  descent argument for the locally unique dates. Compare
  [periodic-mass](periodic-mass.md), which handles fixed periodic patterns,
  and [mechanical-arcs](mechanical-arcs.md), which handles low factor
  complexity. [Two-place echoes](two-place-echoes.md) (#174) shows that
  on an escape with density above 1/log₂3 and algebraic normalized height,
  the unique fraction becomes eventual uniqueness (conditional).
* No effective threshold is known. The submission reports 6144 exhaustive
  and 500 perturbed checks of copy tracing. These were not reproduced here.
