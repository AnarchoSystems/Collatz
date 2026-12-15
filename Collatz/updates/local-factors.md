# Low returns and factor counts on prefixes

**Lean helpers (PR #162, scheduled result 1), formal-pending.** Module
[LocalFactors.lean](../LocalFactors.lean), namespace `Collatz.Factors`.
Not compiled here. The module depends on `run`, `run_add`, `block` and
`ahead` from `Collatz.Factors`.

`ManyBefore x k m N` means there are m dates below N whose length-k parity
blocks `block (run x ·) k` are pairwise different.

* `shift_before`: if s + W ≤ N and `ManyBefore (run x s) k m W`, then
  `ManyBefore x k m N`. A count found in a later window transfers to the
  whole prefix.
* `low_dates`: suppose every date s with s + W ≤ N and run x s < 2^(2h)
  returns below 2^h within W steps. Suppose also x < 2^(2h) and
  j(W+h) ≤ N. Then there is an endTime ≤ j(W+h) with run x endTime < 2^(2h)
  and j·h strictly increasing dates before endTime, all at states
  < 2^(2h). Each round waits for a low return t and then uses the h dates
  t, …, t+h−1. These stay below 2^(2h) because one step multiplies by at
  most a factor bounded via `ahead` and 3^h ≤ 4^h.

## Role and open obligations

These lemmas are bookkeeping for a transfer argument. Suppose states that
stay high produce many distinct factors. Then distinct prefixes either
produce many factors directly or return low repeatedly, and repeated low
visits supply many distinct low states. The arithmetic estimate for high
intervals is not part of this result. The lemmas hold for any map with the
same one-step growth bound, so the mirror and +5 analogues pass. By
themselves they say nothing about cycles or escape.

## The high-interval input (PR #162, scheduled result 3)

**Conditional paper argument.** It depends on Weaver, rStation paper 173
§§2–8 (manuscript), which has not been checked here. The constants are
ineffective. There is no Lean.

**Input H(J, B₁).** Fix J ≥ 1 and an integer B₁ ≥ 2. There is C = C(J, B₁)
such that for all large h and W = Ch the following holds. If a positive y
with 2^h ≤ y < 2^(B₁h) satisfies run y i ≥ 2^h for all i ≤ W, then
`ManyBefore y (2h) (Jh) W`. With B₀ = B₁h this is exactly the hypothesis
`high` of `local_of_high`.

**Case B₁ = 2.** This follows directly from the finite theorem of paper 173
with η = 1/2. The scale l = floor(log₂ y) lies in [h, 2h), and the window
stays ≥ 2^h ≥ 2^(l/2). Apply the theorem with complexity coefficient J.
Then extend each distinct length-l word on the right along the actual
orbit to 2h bits. Distinct prefixes give distinct 2h-words, and the
starting dates do not change.

**General B₁ (sketch, unverified).** Paper 173 ties the factor length to
the bit scale of the start, so this case needs the scale decoupled. Here
is the modification. Suppose there are counterexamples with W/h → ∞ and
fewer than Jh distinct 2h-factors. Run §3 of paper 173 at graph scale 2h.
Averaging gives a graph order k in [h, 2h] with O_J(1) marked vertices
and O_J(k) vertices. The path decomposition and the periodic phases do
not use y. Keep the denominator d = 1.

* After extraction, θ = lim (log₂ y)/k lies in [1/2, B₁]. Every state is
  ≥ 2^(k/2), and at times t ≤ C'k it is 2^O(k). So the short-period
  anchors, which have height 2^o(k), cannot equal states. The binary
  congruence at each periodic entry still bounds the matched length by
  O(k), as in (4) there. Cumulative lengths over k grow with the group
  count, as in (5).
* For t ≤ C'k the inverse slope is y/(current state) times
  Π(1 + 1/(3z)) over the earlier odd states z. This product is
  ≤ exp(C'k/(3·2^(k/2))), so the slope exponents in (6)–(8) are
  ≤ θ − 1/2 + o(1). The inverse translations are polynomially many
  prefix slopes times −1/3, so the same bound holds after scaling by
  the entry slope. The y term keeps exponent θ.
* In (8) the distinguished coordinate therefore has exponent Δ + θ, and
  every competitor has exponent ≤ Δ + θ − 1/2. The common denominator and
  the unshifted coordinates have log height O(k), uniformly in the group
  cutoff. §§5–7 need only a strict gap (here 1/2) to keep the greatest
  monomial. In §8 the final state is 2-integral, the binary exponent is
  unbounded in the cutoff, and fixed slope products have height O(k).
  So the Subspace Theorem gives the same contradiction.

**Obstruction recorded.** Applying paper 173 verbatim when B₁ > 2 fails.
The supplied scale log₂ y then exceeds the factor length 2h, and the
length comparison in its finite theorem runs in the wrong direction.
The rescaling above is meant to repair exactly this step.

**Open obligations.** (i) Verification of paper 173. (ii) A check of the
rescaled §§3–8, in particular the anchor-height and slope-gap claims.
(iii) Effective constants. (iv) Compilation of `local_of_high`.

**Controls and scope.** For large h the small cycles of the mirror (at 5)
and of +5 (at 19) lie below 2^h, so they do not test H. The sketch has no
visible sign-dependent step, and a transfer to other translations is not
claimed. H constrains only windows that stay high. By itself it excludes
no cycle or escape.

## Finite-window superlinear factor counts (PR #162, scheduled result 4)

**Conditional paper corollary.** This combines `local_of_high` (result 2,
formal-pending) with input H(J, B₁) (result 3). No new Lean.

**Statement.** Fix A, B > 0. For all large n there is K = K(A, B) with this
property. For every positive x < 2^(Bn), either two of the first Kn states
of the shortcut map coincide, or more than An distinct length-n factors lie
wholly within the first Kn parity bits. Parity is read before each step.
There is no assumption that the orbit stays high, and n may be much larger
than the starting bit length.

**Derivation (parameters checked here).** Take h = ⌊n/2⌋, an integer
J > 3A, an integer B₁ > 3B + 2, and B₀ = B₁h.

* For large n: B₀ ≥ 2h, and B₁h ≥ B₁(n−1)/2 > Bn, so x < 2^B₀.
* H(J, B₁) supplies W = Ch together with the hypothesis `high` of
  `local_of_high`.
* If the states before W + J(W+h) are pairwise distinct, then
  `ManyBefore x (2h) (Jh) (W + J(W+h))` holds.
* Extend each of these 2h-factors on the right along the actual orbit to
  length n ≥ 2h. Distinct prefixes stay distinct, and the dates do not
  change.
* Jh ≥ 3A(n−1)/2 > An for n > 3.
* With W ≤ Cn/2, any K ≥ (C(J+1) + J)/2 + 2 gives W + J(W+h) + n ≤ Kn.

**Dependence on the input.** For general B the corollary needs H(J, B₁)
with B₁ > 2, that is, the rescaled sketch above, which is unverified. If
only the direct case B₁ = 2 (paper 173 with η = 1/2) is used, the same
derivation proves the statement for B < 1, since then 2h ≥ n − 1 > Bn for
large n. Constants are ineffective throughout.

**Open obligations.** (i) H(J, B₁) for B₁ > 2. (ii) Verification of paper
173. (iii) Compilation of `local_of_high`. (iv) Effective K.

**Controls and scope.** The transfer and the extension step use only
determinism, the one-step growth bound and the parity congruence. They
therefore pass for the mirror and +5 with adjusted constants, and the small
cycles of those maps fall into the collision alternative. The arithmetic
input is invoked only for the ordinary map. The corollary gives no sign
distinction, and high-complexity trajectories are not excluded. It rules
out no cycle and no escape.
