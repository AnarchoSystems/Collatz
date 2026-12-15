# The ternary inverse history at nonnegative forward drift

**Paper theorems (PR #172).** No Lean certificate. Extends
[ternary-history](ternary-history.md) (#164) and reuses its notation and
estimates (2), (4), (5). The submission's finite checks were not
reproduced here (fixed-total injectivity, residue counts and block
permutation on 97,655 inverse words).

Logs and entropies are binary and λ = log₂ 3. Take a stationary two-sided
sequence of positive integer gaps g_i in **inverse** time with finite mean.
The source X_i in the ternary integers satisfies

    3 X_(i+1) = 2^(g_i) X_i − 1,

which determines X uniquely from the gaps, by contraction toward lower
indices. At an odd integer y, g is the number of halvings from the
preceding odd input to y. Let G be the a.s. time average of g.

## Results

* **Entropy and drift.**

      H(g_0 | X_0) ≤ E (G − λ)_+.                                 (1)

  If G ≤ λ a.s., X_0 determines the whole incoming history a.s. This also
  holds for mixtures, and no bounded range of real heights is assumed.
* **Dimension.** Ergodic with E g ≤ λ and gap entropy rate h: the source
  law has exact ternary dimension h/λ ≤ H₂(1/λ) < 1. So it is singular,
  even at critical drift.
* **Digit law.** If moreover h > 0, ternary digits over any moving interval
  of length → ∞ have uniform word frequencies in probability. They are
  asymptotically independent of the aligned gap process (§4). The
  statement integrates to mixtures of components that satisfy the same
  hypotheses.

Example: i.i.d. gaps 1, 2 with probability 1/2 give a singular law of
dimension 1/λ. A measurable rule recovers every incoming gap, yet the
digit paired with each gap is asymptotically fair in the averaged sense
of §4.

Background (manuscripts, not replayed): rStation paper 127 (Weaver,
§§2–3) on inverse laws and paper 150 on entropy costs. The digit argument
adapts rStation paper 170 and a binary small-set argument from submission
#161, which is not in the reviewed context. Here the law may be singular
and the gaps arbitrarily dependent. No priority claim.

## 1. Smoothing the drift

For k consecutive edges and R_i = X_i mod 3^k, resample each record
conditional on R_i as in ternary-history §2, which preserves one-edge laws.
With S_j the sum of the first j gaps, put
D_k = max_{0≤j≤k}(S_k − S_j − λ(k−j)). For the resampled word W,

    k H(g_0 | R_0) ≤ H(W | R_0) ≤ (1+2/k) E D_k + 3 log(2k) + 4,

using c_0 = 0, c_(j+1) = 2^(g_j) c_j + 3^j, 0 < c_k ≤ k 3^k 2^(D_k),
c_k ≡ 2^(S_k) R_0 mod 3^k, and fixed-total injectivity.

Smoothed potential: for fixed m, B ≥ 1 let f_i = min(g_i, B) and
U_i = (1/m) Σ_{j=0}^{m−2} (m−1−j) f_(i+j). Then
g_i − λ ≤ U_i − U_(i+1) + e_i with

    e_i = g_i − f_i + ((1/m) Σ_{j=0}^{m−1} f_(i+j) − λ)_+.

Put both potential values and e_i in the records; they need not match at
joins. Centering each potential at its conditional mean given its residue,
the means telescope, and the endpoint sums are reverse and forward
martingales. Doob gives E D_k ≤ 8mB√(k+1) + k E e_0. Hence, for the
original law,

    H(g_0 | R_0) ≤ (1+2/k)(8mB√(k+1)/k + E e_0) + (3 log(2k)+4)/k.   (2)

Let k → ∞, then B → ∞, then m → ∞. L¹ ergodic convergence gives
E e_0 → E(G−λ)_+, which proves (1). Finite mean gives finite one-gap
entropy. When the conditional entropy vanishes, iterate the recovered gap
and the inverse equation on a common full-measure set.

## 2. Cylinder masses

Assume ergodicity and E g ≤ λ, and let μ be the source law. The first k
gaps determine X_0 mod 3^k, so Shannon–McMillan–Breiman gives
limsup −log μ(R_0)/k ≤ h. Conversely S_k ≤ λk + o(k) and D_k = o(k) a.s.
by the ergodic theorem (uniformly over suffixes). For ε > 0 each residue
has at most (1+ceil((λ+ε)k))(1+k 2^(εk)) compatible words with
S_k ≤ (λ+ε)k and D_k ≤ εk. There are at most 2^((h−4ε)k) cylinders of mass
> 2^(−(h−4ε)k). So the mass of typical words (probability ≤ 2^(−(h−ε)k))
lying in such cylinders is summable. Borel–Cantelli gives the matching
lower bound h. Dividing by λ gives the dimension. The geometric
maximum-entropy bound at mean λ gives h ≤ λH₂(1/λ), so h/λ < 1 (≈ 0.95).
No absolute continuity or mixing rate is used.

## 3. Avoidance of small digit lists

Assume h > 0 and b < h. Any list of ≤ 2^(bn) length-n ternary blocks has
probability o(1), uniformly over the list and its starting digit a ≥ 0.
Given the first a gaps, the block at digit a is a permutation of
X_a mod 3^n, since 2^(S_a) X_0 = c_a + 3^a X_a. Pick b < c < h. Under the
product of the marginals of the first a and the next n gaps, §2 bounds
the mass on cylinders of mass ≤ 2^(−cn) by 2^((b−c)n). The other cylinders
have true probability o(1). The divergence of the joint law from this
product is ≤ H(g_0..g_(n−1)) − nh = o(n). The binary divergence bound then
costs ≤ (o(n)+1)/((c−b)n).

## 4. Digit frequencies aligned with gaps

Let w_d(X) = (X mod 3^d)/3^d on the circle. For d uniform over intervals
I of length → ∞, the law of (w_d(X_0), shift^d g) converges to Lebesgue ×
(gap law). Here shift moves the origin one edge into the past, so digit
d−1 is paired with g_d, the first gap after those that determine w_d.

* Weighted average: include 2^r w_d(X_0) for 0 ≤ r < g_0 with the same
  marker, normalized by E g. Tightness gives subsequential limits.
  2^(g_0) w_d(X_0) = w_(d−1)(X_1) + 3^(−d) mod 1 and stationarity make any
  limit invariant under doubling; tripling with a backward marker shift
  also preserves it. The marker marginal is the gap law (mean ergodic
  theorem, after truncating g_0).
* By Rudolph's ×2,×3 theorem the circle marginal is a mixture of Lebesgue
  and a component of zero tripling entropy. §3 passes to weak limits
  (cover by open arcs; d < n has negligible weight), and also holds after
  multiplying by 2^r with O_r(1) loss. So small cell lists carry vanishing
  mass, which excludes the zero-entropy component. The marginal is Lebesgue.
* Ergodicity of doubling makes the weighted limit a product. The unweighted
  limit is dominated by E g times it and is invariant under tripling ×
  backward shift, which is ergodic. So it equals the product.
* Empirical frequencies of fixed digit and gap words within I converge in
  probability to the product values. A positive deviation along a
  subsequence would yield another dominated invariant limit. No a.s.
  normality is claimed.

## 5. Integer trajectories

On empirical inverse odd-edge windows of least laps, or of prefixes of
one escape, gap means are ≤ λ + o(1) by telescoping log heights,
distinctness and the harmonic sum. So the laws are tight. Every stationary
subsequential limit has E g ≤ λ, and its residues agree with the integer
residues at each fixed precision. For ergodic limits the decoder and
dimension statements apply, and the digit law applies if h > 0.

**Obstruction.** For nonergodic limits, (1) charges ambiguity only to
components with G > λ. A bound on the overall mean does not control each
component. The limits take orbit length first and precision second, so
nothing follows at precision growing with orbit length.

**Elementary list bound (no ergodicity, growing precision).** For k → ∞
with k = o(N), at least 7% of the N odd inputs, along a fixed escape or on
growing primitive laps, lie mod 3^k in a common list of ≤ 3^(0.99k)
residues. Take all k-gap words with sum ≤ floor(1.63k) and residues
c_k/2^(S_k). There are binom(floor(1.63k), k) of them, with exponent per k
≤ 1.63 log 1.63 − 0.63 log 0.63 ≈ 1.5689 < 0.99λ ≈ 1.5691. The mean of
S_k/k − 1 over windows is ≤ λ − 1 + o(1), so Markov leaves a fraction
≥ 1 − (λ−1)/0.63 − o(1) > 0.07. For cyclic windows k may be a full lap.
This is a numerical instance of the rare-source idea of rStation paper
150, which reports the stronger limiting Haar-null mass 0.08855… for
escape (not replayed). It does not give prediction of a unique history.

## Controls and open problem

* The mirror and +5 use the normalized source X = y/b, with b = −1 or 5,
  in the ternary integers. The same equation and conclusions hold, so no
  map is separated.
* Cycles and escape: both are constrained only through stationary limits,
  and neither is excluded.
* **Mixed bases.** [Mixed numerals](mixed-numerals.md) (#181) applies the
  fixed-total recovery of §1 to prove digit laws in bases 2^a3^b for
  polynomially small values.
* **Open.** Show that the arithmetic of positive integer inputs (the +1)
  forces a violation of the prediction or the digit law. Control
  nonergodic limits and precision that grows with orbit length.
