# Can both small-prime observations use distinct primitive rows?

15 December 2026. [PrimitiveProbes.lean](../PrimitiveProbes.lean)
connects the [frequency estimate](small-hits.md) with the
[prime assignment](prime-assignment.md) in the arithmetic source.

For the state y at cut i and b in {0,1}, choose the unique shift
s = b + 385j with 0 ≤ j < 6 and y+s ≡ 1 mod 6. This choice depends
only on y mod 6. It preserves the test for each of 5,7,11 on y+b.
Use the integral row

    (A_i, C_i + 2^i s),     A_i x + C_i = 2^i T^i(x).

On (x,1) the value is 2^i(y+s). All rows are primitive since A_i
is a power of three and the value is a unit at three. Two proportional
rows would give equal values after cross multiplication by the slopes.
Their 2-adic valuations then force equal cuts, and the residues modulo
385 force equal b. These are Std results primitive and distinct.

## How large is the discarded weight?

Take both rows for 0 ≤ i < t, with t positive. Let P be the product
and L the LCM of the 2t values. Write H for the number of cuts where
one of 5,7,11 divides y(y+1). The checked theorem loss gives

    385 P ≥ 2^((t−1)²) · 5^H · L.

Every term at cut i contains exactly i powers of two, so the displayed
dyadic contribution to P/L is exact. For each hit choose a single
witnessing prime from one of the two probes. The LCM needs at most
one copy of each chosen prime beyond the product of the residuals
(extract). For a nontrivial lap H ≥ t/32. For escape 92H > 3t−104
eventually. Thus after removing the dyadic term, the discarded
logarithmic weight is at least H log 5 − log 385.

## Comparison with the release, on paper

Each row completes to a determinant-one integral matrix by Bézout.
For positive first coefficient A, a second row (u,v) can be taken
with 0 ≤ u < A and v = (1+Bu)/A for first row (A,B). All entries
are at most 1927·3^t by the offset bound. The primitive pair and
nonvanishing conditions in M91655 and M69642 hold. The remaining
filtration and degree conditions are separate inputs.

For k = 2t and fixed positive R, the M69642.w023137 allowance
contains C k³ R² log(2H_matrix), already at least cubic for fixed
positive C. Even the quadratic dyadic term falls short. Moreover
discarded weight controls an absolute error from above. Its lower
bound alone gives no sign for the centered pairing difference.
The shifts also create artificial coincidences at small primes.
Indeed replacing 385 by a multiple coprime to six can preserve
arbitrarily many tests at the cost of larger coefficients.

The row argument extends on paper to the mirror and +5 using signed
corrections and the same two shifts. The +1-specific input remains
the [frequency certificate](small-hits.md), which fails edgewise
for both controls. No descent follows. Can a fixed small family of
rows detect the loss while keeping the height allowance small?
