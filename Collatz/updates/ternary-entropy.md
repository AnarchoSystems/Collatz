# The ternary inverse history at nonnegative forward drift

**Paper theorems.** Can a ternary source hide the branch leading into
it, even if its digits look uniform? Write λ = log₂ 3. Use a stationary
two-sided sequence of positive integer gaps g_i in **inverse** time,
of finite mean. The source X_i in the ternary integers satisfies

    3 X_(i+1) = 2^g_i X_i − 1.

This specifies X uniquely from the gaps by contraction towards lower
indices. At an odd integer y, g is the number of divisions on the way
from the preceding odd input to y. Logs and entropies are binary.

* Write G for the almost sure time average of g. Then

      H(g_0 | X_0) ≤ E (G − λ)_+.                                (1)

  In particular if G ≤ λ almost surely the whole incoming history
  is determined by X_0 almost surely, even for mixtures. No bounded
  range of real heights is assumed.
* In the ergodic case with E g ≤ λ and gap entropy rate h, the source
  law has exact ternary dimension h/λ, always strictly below one.
* If also h > 0, the digits in **any moving interval** of length
  tending to infinity have uniform fixed-word frequencies in probability.
  Moreover they are asymptotically independent in joint frequencies
  of the corresponding gaps. The precise alignment is given below.
  These frequency statements extend by integration to mixtures of
  components satisfying the same conditions.

For example, independent gaps 1 and 2 with equal probabilities yield
a singular law of dimension 1/λ. A measurable rule can recover every
incoming gap from it. Still the digit paired with a particular gap
is asymptotically fair in the averaged sense below.

This extends the [height-band argument](ternary-history.md). Background
includes [Weaver, paper 127, §§2–3](https://rstation.ai/problems/collatz/papers/127)
on inverse laws and [paper 150](https://rstation.ai/problems/collatz/papers/150)
on entropy costs. Here the law can be singular and the gaps arbitrarily
dependent. The digit argument adapts [paper 170](https://rstation.ai/problems/collatz/papers/170)
and the [binary small-set argument](https://github.com/AnarchoSystems/Collatz/pull/161).

## 1. Smoothing the drift

Use the counting and resampling estimates (2), (4) and (5) of the
[height-band note](ternary-history.md). Here are details of the
application. For k consecutive edges and R_i = X_i mod 3^k, resample
each record conditional on R_i with its original conditional law,
carrying the sampled R_(i+1) to the next step. This preserves the
one-edge laws. With S_j the sum of the first j gaps, put

    D_k = max_{0≤j≤k} (S_k − S_j − λ(k−j)).

For W the resampled k-word,

    k H(g_0 | R_0) ≤ H(W | R_0)
       ≤ (1+2/k) E D_k + 3 log(2k) + 4.

The first inequality reveals the residue before each gap. For the
second, c_0=0, c_(j+1)=2^g_j c_j + 3^j give

    0 < c_k ≤ k 3^k 2^D_k,      c_k ≡ 2^S_k R_0 mod 3^k.

At fixed S_k the numerator determines the word by peeling off the
last summand and taking 2-adic valuations, with the first gap obtained
from the total. The count follows by encoding S_k, ceil D_k and the
index in this residue class.

For fixed m,B ≥ 1 let f_i = min(g_i,B), and put

    U_i = (1/m) ∑_{j=0}^{m−2} (m−1−j) f_(i+j).

Then g_i − λ ≤ U_i − U_(i+1) + e_i with

    e_i = g_i − f_i + ((1/m) ∑_{j=0}^{m−1} f_(i+j) − λ)_+.

Include both potential values and the error in the original records.
They need not match at joins after resampling. The two martingale
bounds of §2 there, with potential −U, give

    E D_k ≤ 8 m B √(k+1) + k E e_0.

Indeed subtract the conditional mean of each potential given its own
residue. The means telescope, and the two centered endpoint sums
are reverse and forward martingales respectively. Thus for the
**original** law

    H(g_0 | R_0) ≤ (1+2/k)(8mB√(k+1)/k + E e_0)
                       + (3 log(2k)+4)/k.                         (2)

First send k to infinity, then B, then m, using L¹ ergodic convergence.
This proves (1). Finite mean gives finite one-gap entropy. When the
conditional entropy vanishes, iterate the recovered gap and the inverse
equation on a common full-measure set.

## 2. Cylinder masses

Assume ergodicity and E g ≤ λ. Write μ for the source law. The first
k gaps determine X_0 mod 3^k, so Shannon–McMillan–Breiman gives the
upper bound h on the limsup of −log μ(R_0)/k, where μ(R_0) denotes
the sampled cylinder mass. Conversely S_k ≤ λ k + o(k) and D_k=o(k)
almost surely by the ergodic theorem, uniformly over suffixes by
subtracting prefix errors. Fix ε>0. For every residue there are at most

    (1+ceil((λ+ε)k))(1+k 2^(εk))

compatible words with S_k ≤ (λ+ε)k and D_k ≤ εk. Among words meeting
these constraints and having probability ≤ 2^(−(h−ε)k), the mass
falling into cylinders of mass > 2^(−(h−4ε)k) is summable in k:
there are at most 2^((h−4ε)k) such cylinders. Borel–Cantelli and
eventual typicality prove the lower bound h. Divide by λ for dimension.
The geometric maximum-entropy bound at mean λ gives

    h/λ ≤ H₂(1/λ) < 1

with H₂ binary entropy. In particular μ is singular even at critical
drift. This proof uses neither absolute continuity nor a mixing rate.

## 3. Uniform avoidance of small lists

Assume h > 0. For any b < h, any list of at most 2^(bn) possible
length-n blocks of ternary digits has probability o(1), uniformly over
its starting digit a ≥ 0 (units digit numbered zero) and the list.

Given the first a gaps, the block is a permutation of X_a mod 3^n,
since 2^S_a X_0 = c_a + 3^a X_a. Under the product of the marginal
laws of the first a and next n gaps, §2 bounds the probability on
cylinders of mass ≤ 2^(−cn) by 2^((b−c)n), with b < c < h. Other
cylinders have actual probability o(1). The divergence of the true
joint law from this product is at most H(g_0,...,g_(n−1)) − nh = o(n)
by decreasing conditional entropies. Applying the binary divergence
bound to the small event costs at most (o(n)+1)/((c−b)n).

## 4. Digit frequencies and aligned gaps

Let w_d(X) = (X mod 3^d)/3^d on the circle. For d uniform over any
interval I of positive integers whose length tends to infinity, the
joint law of

    (w_d(X_0), shift^d g)

converges to Lebesgue times the original gap law. Shift moves the origin
one edge into the past. Thus the leading trit of w_d, digit d−1,
pairs with g_d, the first gap **after** the d used to specify it.

First include in the average all points 2^r w_d(X_0), 0 ≤ r < g_0,
with the same gap marker and normalize by E g. Marginal and joint
limits exist along subsequences by tightness (the marker laws are
uniformly absolutely continuous by integrability). Any such joint
limit is invariant under doubling the circle alone. The sum telescopes
in r since

    2^g_0 w_d(X_0) = w_(d−1)(X_1) + 3^(−d) mod 1.

Stationarity moves X_1 to X_0 while changing the marker to shift^(d−1) g.
End effects and the geometric error vanish. Tripling the circle and
shifting the marker backwards also preserves the limit by telescoping
in d. The marker marginal is the original law by the mean ergodic
theorem, first truncating g_0.

The circle marginal is jointly invariant under doubling and tripling.
By [Rudolph's theorem](https://doi.org/10.1017/S0143385700005629) it
is a mixture of Lebesgue and a measure of zero tripling entropy.
The latter component cannot occur. For the r=0 observations, §3
gives vanishing mass on any union of ≤ 2^(bn) level-n ternary cells
as n grows, with 0 < b < h. This passes to weak limits by covering
with open arcs adding adjacent cells (use a slightly larger exponent),
and d<n has negligible weight for fixed n. For each fixed r the same
holds after multiplying by 2^r, since preimages meet only O_r(1) cells
per target cell. Truncate r using E g < ∞. A zero-entropy component
would concentrate almost all its mass on such lists by Markov's
inequality for n-cell information. Thus the marginal is Lebesgue.

Ergodicity of Lebesgue for doubling now makes this weighted joint
limit a product: conditional circle laws for any marker event are
doubling invariant and dominated by a multiple of Lebesgue. The
unweighted joint limit is dominated by E g times that product and
is invariant under tripling times backward shift. The product is
ergodic since tripling is mixing and the gap law ergodic. This proves
the asserted product limit.

In fact the empirical frequencies within I for a sampled path converge
**in probability** to the product probabilities for any fixed digit
and gap words (ternary endpoints are null). Otherwise conditioning
on a fixed positive deviation along a subsequence would give another
invariant limit dominated by a multiple of the product, impossible
by the same ergodicity. This does not claim almost sure normality.

## 5. What this says about integer trajectories

Take empirical inverse odd-edge windows along least laps or prefixes
of one escape. The gap means are at most λ+o(1), by telescoping log
heights, distinctness and the harmonic sum. Hence the gap laws are
tight. Any stationary subsequential limit has E g ≤ λ by truncation,
and its source residues agree with the integer residues for every
fixed precision by the recurrence. If the limit is ergodic, the
decoder and dimension conclusions apply, and the digit law applies
if h>0. For nonergodic limits (1) charges ambiguity to components
with negative forward drift. A bound on the overall mean alone does
not control each component. The limits here take orbit length first,
then digit precision. No uniformity at precision moving with orbit
length follows.

For comparison, here is a numerical instance of the rare-source idea
in [Weaver, paper 150](https://rstation.ai/problems/collatz/papers/150),
which also gives the stronger limiting Haar-null mass 0.08855... for
escape. This finite calculation requires **no** ergodicity,
and allows growing precision. For k tending to infinity with k=o(N),
at least 7% of the N odd inputs on either family lie modulo 3^k
in a common list of at most 3^(0.99k) residues, for all sufficiently
large N (along a fixed escape or growing primitive laps). Indeed use
all k-gap words of sum at most floor(1.63k), taking the corresponding
residue c_k / 2^S_k. There are binom(floor(1.63k),k) such words by
recording the k partial sums. The binary entropy bound has exponent
per k at most

    1.63 log₂(1.63) − 0.63 log₂(0.63) < 0.99 log₂ 3.

The mean over complete windows of (S_k/k − 1) is at most λ−1+o(1)
by nonnegativity and the overall mean bound. Markov's inequality
leaves fraction at least 1−(λ−1)/0.63−o(1) > 0.07. The same proof
allows k up to a full lap for cyclic windows. This elementary list
bound does not imply prediction of a unique history.

The mirror and +5 have the same normalized source X=y/b for translation
b=−1 or 5 in the ternary integers, so these results do not separate
them. The open problem is to force a violation of the prediction or
digit law from the arithmetic of positive integer inputs.
