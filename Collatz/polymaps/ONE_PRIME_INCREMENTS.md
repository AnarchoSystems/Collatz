# A lower bound for simulating independent increments

Work in progress for [R12](COMPUTABILITY.md#one-contraction-prime).

I get a partial obstruction that tolerates repeated roots, affine steps, counter-dependent branch choices and actual valuation stripping. It applies to a fixed encoding at a returning control state, not arbitrary simulations.

Fix a prime p and a rational polynomial F(X,Y) encoding (a,b) by the positive p-unit F(p^a,p^b) for sufficiently large a,b. Suppose its exponent vectors span rank two. This is necessary for injection on the whole high quadrant, since rank one encodes only one linear combination. The constant term is nonzero by the unit condition.

One paid step applies one of finitely many fixed rational polynomials Q to the register and then strips **all** factors of p for free. Residue polynomial branches fit by absorbing the class substitution into Q. Consider incrementing coordinate j and returning to the same F. Put the j-th counter at N² and the other at N.

**Claim.** If the nonconstant terms of F have different exponents in coordinate j, this increment requires Ω(log N) paid steps as N grows (or is unreachable). At least one coordinate meets that condition. Even when the exponents are equal, a short return of this kind can use only affine branches.

**Proof.** Order exponent pairs lexicographically with j first. Symbolically track Laurent polynomials H starting at F. Given the actual branch Q at a step, write L = Q(H). If γ is its least exponent vector and c the corresponding coefficient, normalize by dividing L by the monomial of exponent γ and the scalar p^v_p(c). This makes the least exponent zero. A zero or constant intermediate cannot yield the desired final identity.

Why this symbolic operation is valid even for a varying branch itinerary: throughout k steps all exponent coordinates in absolute value and the log of a common denominator plus the log of the sum of absolute integer numerators are bounded by C^(k+1), for some fixed C > 1. In detail, substituting into one fixed Q multiplies the exponent bound by at most its degree, and raises the denominator and numerator norm (both taken at least one) to at most that power times a fixed constant. Translating exponents costs at most another factor two. Clearing the scalar p-valuation costs at most the current numerator norm or denominator as a factor. Enlarge C to cover the final subtraction of the target as well.

For k ≤ ε log N with ε small these bounds are o(N). At (N²,N) in the ordered coordinates distinct exponent pairs evaluate to powers of p whose exponents are in lexicographic order and differ by at least N. Coefficient valuations are o(N), so the least term uniquely determines the valuation. Thus normalization computes the actual stripping. The same unique-minimum argument applied to the difference from the target proves that numerical success forces a Laurent polynomial identity H_final = F(...,p X_j,...).

Exponent span cannot increase at any step, even with the monomial translation, since γ belongs to the old span. Hence every intermediate has rank two. Let α > β > 0 be its two greatest exponent vectors, with coefficient ratio r = second / first. For Q of degree d, the top pair before normalization is dα and (d−1)α+β. Even the second lies above (d−1)α, so lower powers of H in Q cannot interfere. The difference α−β survives and r becomes d r. Normalizing changes neither quantity.

Consequently the product of the branch degrees equals p^(β_j−α_j) ≤ 1, using the initial pair at F and the target identity. Every branch is affine. An affine step can only lower the greatest exponent lexicographically, by subtracting its nonnegative least exponent. Since the final greatest exponent is unchanged, every such translation was zero. The result is therefore A F + B for constants A,B. Comparing coefficients now forces every nonconstant monomial to have the same j-th exponent. This proves the claim.

**Checks and boundary.** F = 1+X+XY is injective on positive counters. At p=2 the first increment is indeed possible by 2x−1, while the second is obstructed. For X=2^N, Y=2^(N²), N=3..12, I tested the second increment after each of 1..4 odd updates on each of the 119 quadratics from the repo sweep. Zero hits in 4,760 comparisons. Also zero in 120 comparisons for k², (k+1)², (2k−1)² on x=2k+1, and 120 for the odd updates of 3x+1, 3x−1 and 3x+5. The rank-one family 1+XY does permit a nonlinear increment with k(4k+1). These finite checks are controls only.

This does not decide Q1′. Unbounded simulation overhead, a different encoding, or control graphs without both increment returns could evade it. It makes no claim about Collatz cycles or escape.
