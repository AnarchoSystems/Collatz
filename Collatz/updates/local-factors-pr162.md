> Original paper from [PR #162](https://github.com/AnarchoSystems/Collatz/pull/162). See the [edited research note](local-factors.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# Many short factors before a collision

15 December 2026. **Conditional Lean transfer and paper theorems.**
Can an orbit starting with O(n) bits run for arbitrarily many
multiples of n steps, without repetition, using only O(n) distinct
length-n parity words? For shortcut Collatz on integers the answer
is no. This is a finite window, with **no assumption of staying
high**, and n can be much larger than the starting bit length.

## Statement

Fix A,B > 0. For all sufficiently large n there is a uniform
integer K = K(A,B) with the following property. From a positive
integer x < 2^(Bn), either two of the first Kn states coincide or
more than An distinct length-n factors occur wholly in the first
Kn parity bits. Here the step halves even inputs and sends odd
inputs to (3x+1)/2. We read parity before the step.

The proof uses [Weaver, paper 173, §§2–8](https://rstation.ai/problems/collatz/papers/173)
as an external paper input. That paper already gives superlinear
factor complexity of an entire aperiodic rational orbit. Its finite
theorem takes the factor length to be the starting bit scale and
requires a lower bound throughout the window. We give the scale
adjustment below and a finite transfer removing the lower bound.
The arithmetic constants are ineffective.

## The checked transfer

[LocalFactors.lean](../LocalFactors.lean) builds on
[Factors](../Factors.lean). ManyBefore x k m N requires m distinct
length-k factors starting at dates strictly below N. They may extend
through another k−1 bits.

In local_of_high let the test length be 2h, target count Jh,
starting ceiling 2^B₀ with B₀ ≥ 2h, and W a horizon. The explicit
hypothesis high says every start between 2^h inclusive and 2^B₀
exclusive that stays ≥ 2^h through time W supplies Jh distinct
factors starting before W. Under that hypothesis, for x < 2^B₀
the same count follows if the states before W + J(W+h) are distinct.

Indeed if there are too few factors, within W steps there is a
visit below 2^h. Record that date and the next h−1 dates. Even at
offset h the state is still below 2^(2h), since each step at most
doubles. From there another low visit is forced within W steps,
and so on. The J recorded intervals are disjoint. All Jh states
are below 2^(2h) and distinct, so the parity congruence distinguishes
their 2h-bit words. The theorem low_dates implements the interval
selection. The theorem shift_before translates the high alternative
back to the initial time. No arithmetic descent theorem is assumed
as an axiom in the file.

## The high-interval input on paper

For fixed J and integer B₁ ≥ 2 we need W = C h such that a positive
integer y in [2^h,2^(B₁h)) staying ≥ 2^h through W gives at least
Jh factors of length 2h starting before W. When B₁ = 2 this follows
directly from paper 173 with η = 1/2. Indeed the supplied scale
l = floor(log₂ y) lies in [h,2h]. Use its theorem with complexity
coefficient J and extend each distinct l-word on the right to 2h
bits on the actual orbit. The starting dates do not change.

For general B₁ we use the proof of that paper with the scale
decoupled. Here are the details of the modification so that a
change in the direction of the length comparison is not implicit.
Suppose W/h tends to infinity along counterexamples with h tending
to infinity. The length-W word has fewer than Jh factors of length
2h. In §3 of paper 173 use 2h for the graph scale. Its averaging
gives graph order k in [h,2h] with O_J(1) marked vertices and
O_J(k) vertices. Neither the finite path decomposition nor the
periodic phase construction uses y. Keep the notation of §§3–8
there, with denominator d = 1.

* After extraction θ = lim (log₂ y)/k now belongs to [1/2,B₁].
  Every state in the window is at least 2^(k/2). At t ≤ C'k
  the elementary height bound is 2^O(k) with constant depending
  on C',B₁. Thus the short-period anchors of height 2^o(k)
  cannot equal those states. The binary congruence at the entry
  to a periodic interval still bounds its matched length by O(k)
  as in (4). The initial word and each fixed number of complete
  groups therefore fit, with the cumulative lengths divided by
  k unbounded as the group count grows, by (5).
* At t ≤ C'k the inverse slope is
  y divided by the current state times the product of factors
  1+1/(3z) over preceding odd states z. The product is bounded
  by exp(C'k/(3·2^(k/2))). Thus in (6)–(8) the exponent bound
  for the slopes is θ−1/2+o(1). The inverse translations are sums
  of prefix slopes times −1/3 at odd dates, so polynomially many
  summands and the 2^o(k) anchors preserve this bound after scaling
  by the entry slope. The initial y term retains exponent θ.
* Consequently in (8) the distinguished coordinate has exponent
  Δ+θ and every competing term at most Δ+θ−1/2. The common
  denominator and every unshifted coordinate still have log height
  O(k) independently of the group cutoff. The construction in
  §§5–7 needs only a strict gap, here 1/2, to preserve its greatest
  monomial. In §8 the final state is 2-integral, the cumulative
  binary exponent is unbounded in the group cutoff, and all fixed
  products of slopes have log height O(k). The same shifted forms
  therefore give the Subspace Theorem contradiction.

This is a reuse of the paper's arithmetic argument, not a formal
verification of it. An alternative for the dictionary application
below avoids the scale adjustment entirely.

Take h = floor(n/2), choose J > 3A and B₁ > 3B+2, and set
B₀ = B₁h. The transfer applies for large n. Extend the factors
to length n and choose K large enough that W+J(W+h)+n ≤ Kn.
This proves the statement.

## Arbitrary finite dictionaries

In particular, fix r and C ≥ 1. Given at most r binary words of
lengths in [n,Cn], only boundedly many can be concatenated from
such a start before a state repeats. A length-n factor meets at
most two tiles, so there are at most (r+r²) ceil(Cn) choices,
including a possible final single tile. Apply the statement above.
There is no assumption on frequencies, order, weight spread or
substitution rules. For equal lengths this removes the restrictions
in [EqualTiles](../EqualTiles.md) and [WeightRelations](../WeightRelations.md)
at the cost of ineffectivity.

Here is a separate **boundary collision** proof that also permits
signed rational starts with odd denominator and ordinary height
≤ 2^(Bn). It gives two equal states at actual tile boundaries,
even when the denominator is too big for the low-date count. It
adapts the translated Laurent rows of paper 173, §8. The new use
is to force cancellation in each coefficient at each bounded
binary degree, then reconstruct a boundary state from a bounded past.
For comparison [paper 104](https://rstation.ai/problems/collatz/papers/104)
treats growing dictionaries under additional restrictions.

Suppose there were examples with n and the number of tiles both
tending to infinity and distinct boundary states. Pass to fixed
alphabet size and stabilize each fixed label prefix by diagonal
extraction. For label i use the inverse affine map

    X_j = d_i + λ_i X_(j+1),    λ_i = 2^(length_i) 3^(−weight_i).

X_j denotes the state before tile j. The d_i have odd denominators
and log height O(n), by composing the inverse branches z ↦ 2z
and z ↦ (2z−1)/3. Let M_j be the product of the first j slopes,
M_0 = 1. For fixed N and all sufficiently late examples,

    X_0 − ∑_{j<N} M_j d_(i_j) = M_N X_N.                    (1)

Here i_j is the label at j. In particular v₂(M_N) ≥ Nn.

Use sequences modulo eventual equality, extracting further so each
fixed polynomial in the slopes, translations and X_0 over the
rationals either vanishes eventually or is eventually nonzero.
The resulting ring is a domain. Take limits of length_i/n in [1,C].
Modulo constant rational sequences the slopes generate a finitely
generated free abelian group Γ. Indeed their values are positive,
so constant powers imply constant elements. Fix lifts of a basis
and denote their Laurent monomials by γ^e. All are {2,3}-units.
Their degrees w(e) = lim v₂(γ^e)/n are additive. Each tile slope
is a constant times a monomial of degree at least one.

Distinct monomials are rationally linearly independent. Otherwise
pass to a minimal vanishing sum, divide by one term and apply the
nondegenerate S-unit equation theorem. Some ratio is constant on
an infinite subsequence and hence eventually constant by the
polynomial tests, impossible. Write F for their rational function
field. Choose an F-basis Y_b from the span of X_0 and the d_i,
using those very generators. The all-zero case repeats immediately.
Clear denominators by a common nonzero Laurent polynomial D so

    D X_0 = ∑ P_(0,b) Y_b,     D d_i = ∑ P_(i,b) Y_b,

using index 0 for the start and labels 1 through r. Let U bound
the absolute degrees of the finitely many monomials in the P's.
For each b form the locally finite sum

    P_(0,b) − ∑_{j≥0} M_j P_(i_j,b).                         (2)

Local finiteness below every degree cutoff follows from w(M_j) ≥ j,
where constants have degree zero.

**Every coefficient in (2) vanishes.** Suppose some column has
a surviving monomial of smallest degree, breaking ties by a fixed
translation-invariant lexicographic order. Its exponent e_* and
coefficient persist in that column of every sufficiently long
truncation. For clarity we give the height argument. Multiply all
Y_b by the original odd denominator to give S-integers Z_b for
S = {∞,2,3}. Each log height is ≤ C₀ n independently of N. The
fixed truncated row on the Z_b evaluates by (1) to the original
denominator times D M_N X_N. Its valuation at two is ≥ (N−C₁)n
for large n, since D has log height O(n) and X_N is 2-integral.
The pivot Z_b γ^e_* has valuation ≤ C₂ n independently of N.

Fix N large, then a finite integer exponent box E centered at zero
large enough that at least half the box shifts s carry the whole
truncated support into E. Use coordinates Z_b γ^e for e in E and
all b. At infinity and three use coordinate forms. At two replace
the coordinate at the pivot column and exponent s+e_* by the
row shifted by γ^s for each admissible shift. These forms are
independent since on the replaced columns they are triangular by
the degree order with lexicographic ties. The unmodified product
of local absolute values is at most 2^(C₀ n l |E|) for l basis
elements by the S-unit product formula. Each replacement saves
at least (N−C₁−C₂)n bits. Choose N so the product is ≤ 2^(−n)
after replacement. Projective height is ≤ 2^(C_E n) for this
fixed box. The rational S-integer Subspace Theorem in
[paper 173, §2, equation (1)](https://rstation.ai/problems/collatz/papers/173)
forces a fixed nonzero rational relation along an infinite
subsequence. After clearing denominators it persists by extraction.
This contradicts independence over F and independence of the
monomials. Thus (2) vanishes as claimed.

At boundary j, divide the truncation just before j by M_j in
every column. By (2) these Laurent polynomials contain no term
of degree below −U, since the remaining tail divided by M_j
has none. For j > 2U+1 the initial polynomial and all terms more
than 2U+1 tiles back have degree below −U after division. The part
of degree ≥ −U is therefore determined by only the last
ceil(2U+1) labels, since M_t/M_j for t < j is the reciprocal of
the intervening product. The entire divided row is this part.
By (1) it gives D X_j on the Y_b. Two equal finite pasts at late
fixed indices force equal boundary states eventually, a contradiction
by pigeonhole. This argument works with any fixed odd translation
since only the inverse translations change.

## Scope

For a fixed escape, if N/n tends to infinity and n tends to infinity,
the number of n-factors inside the first N bits divided by n tends
to infinity. This localizes the whole-orbit conclusion of paper 173.
For hypothetical primitive cycles of growing period t, take the cut
at the minimum. The polynomial minimum bound in
[paper 210, equation (2)](https://rstation.ai/problems/collatz/papers/210/v1)
ensures the starting ceiling for n ≥ c log₂ t with any fixed c > 0.
Thus for such n with n = o(t) the same superlinear ratio holds
inside one lap. Cyclic rotations need no further proof for cyclic
factor counts. No bound here rules out high-complexity trajectories.

The parity congruence and low-date selection also work for the
mirror and +5 with adjusted size constants. Their small cycles
meet the collision alternative, for example the mirror cycle at
5 and the +5 cycle at 19. The local arithmetic input was invoked
only for the ordinary map. There is no sign distinction in the
dictionary argument.
