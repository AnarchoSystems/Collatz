# How much of a cycle must depart from a simple schedule?

**Paper proofs (PR #165).** The onsets are ineffective and there is no Lean
certificate. The proofs depend on the distinct-correction inequality (D) of
[DistinctCorrections](../Shared/DistinctCorrections.md) (#163), which is
itself a paper proof with an open small-sum input. Logs are binary,
λ = log 3 and β = λ − 1.

## Results

* **Mechanical arcs on cycles.** Take a primitive positive cycle with p odd
  departures and S shortcut steps. Retain a fixed number of disjoint arcs of
  consecutive odd departures, each following its own mechanical schedule of
  slope S/p. Let t be the number of freely rewritten odd departures. Then

      t/p ≥ λ/(2λ−1) − o(1) = 0.73042… − o(1).

  This sharpens asymptotically the one-cut fraction 0.575327 of rStation
  paper 237 (C431, manuscript), whose explicit finite bounds serve other
  purposes. For arcs of linear factor complexity without a clock condition
  the bound is t/p ≥ 1/λ − o(1) = 0.63093… − o(1).
* **Horizon for parity complexity.** Take N consecutive distinct states from
  x, and let P(h) be the number of distinct length-h factors of the N parity
  bits. For even h → ∞ with N/h and (log x)/h bounded,

      N ≤ log x + 11 (P(h)+h)²/h + o(h).                         (1)

  So on any escape from fixed x, ceil(Kh) bits contain more than Ah factors
  for K > 11(A+1)² and all large even h. This quantifies the horizon
  dependence raised in submission #162, which is not in the reviewed
  context. Nothing is claimed for K growing with h.

## Covering lemma

Let a word of length N have P distinct factors of length h = 2m, and let
0 < ε < 1. Then it can be partitioned into boundedly many pieces whose
distinct lengths sum to at most

    3P + 3m + 2εN.                                               (4)

The number of pieces depends only on N/m and ε.

* Use grid cells of length m and pay literally for the first cell and the
  tail (≤ 3m in total).
* An interior cell at i is contained in the m candidate words starting at
  i−m+1..i. If some candidate was already stored, copy from it. Otherwise
  store the union region. If it has r distinct candidate words, the r over
  new regions sum to ≤ P.
* If r < m, there are equal candidates at u < v among starts 0..r and at
  p < q among starts m−1−r..m−1. The middle of the region splits into two
  periodic strings, with periods v−u and q−p.
* A periodic string of period d costs ≤ d + εm with a tile of length about
  max(d, εm). The fringes and periods cost ≤ 2r, so a region costs
  ≤ 3r + 2εm.
* Refine the stored pieces once at all requested endpoints.

## Proof of (1)

Call an input low if it is below 2^h. There are at most P(h)+h low inputs,
since equal parity words force congruence mod 2^h.

1. Keep the maximal runs of inputs ≥ 2^(h/4) that reach 2^h. Each run after
   the first spends ≥ h low dates before reaching 2^h, because β < 3/4.
   So there are ≤ 1 + (P(h)+h)/h runs.
2. Apply (4) and (D) to each run at scale n = h. With Q = P(h)+h, each run
   costs ≤ 5Q plus εN and o(h) terms, since 3λ < 5 and 1/4 + 3λ/2 < 5.
3. Sum: N ≤ log x + Q + 5Q(1+Q/h) + 2λεN + o(h) ≤ log x + 11Q²/h + ….
   Let ε → 0.

## Proof for several arcs

On the cycle, 0 < S − λp = O(log(p+1)). Since S − λp ≤ p/(3M ln 2) for the
minimum M, and the linear form S ln 2 − p ln 3 is at least p^(−O(1)) (Baker),
log M = o(p) and all log heights are O(p).

A mechanical arc places its ones at floor(js+θ) − floor(θ), so its factors
come from a rotation of slope 1/s with ≤ h+1 boundary points. It therefore
has linear complexity, and V = gs + O(1) for odd length g and shortcut
length V.

Let R be the total retained shortcut length. We show

    R ≤ βt + o(p).                                               (5)

* Take h ≈ δp, cut at the minimum, and consider maximal runs ≥ 2^(h/4)
  that contain a retained date ≥ 2^h. Their number is bounded independently
  of δ, because each run is assigned to an arc and each extra run spends h
  low dates inside that arc.
* Apply (D) to each run. Retained portions cost O(h) + O(εp) by (4). A free
  piece costs only β per odd step plus O(log p) by the free-piece bound in
  DistinctCorrections.
* Let δ, ε → 0.

Since R ≥ p − t, (5) gives t/p ≥ 1/λ − o(1). If R = λ(p−t) + o(p), as for
mechanical arcs, then t/p ≥ λ/(2λ−1) − o(1). The slopes on different arcs
may vary, provided they tend to λ.

## Scope and open obligations

* **Escape.** By (1), a linear-complexity stretch of N distinct states must
  start at x ≥ 2^(N−o(N)). An escape need not contain such a stretch.
* **Controls.** For a fixed odd translation, including the mirror and +5,
  corrections scale by a constant and the linear form is used in absolute
  value. Both results survive, so they do not distinguish the ordinary map
  and exclude no cycle.
* **Open.** The open input of #163, effective onsets, and arcs that are
  neither mechanical nor of linear complexity.
* The submission reports exhaustive covering checks on words of length
  ≤ 14, on 1600 perturbed periodic words (209132 cases) and on 11505
  mechanical factor tests. These were not reproduced here and do not
  certify the asymptotics.
