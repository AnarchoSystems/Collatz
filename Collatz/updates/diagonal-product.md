# How much prime-power overlap can two products have?

14 December 2026. The owner requested publication directly on main.
[DiagonalProduct.lean](../DiagonalProduct.lean) extends the
[unequal-cut estimates](../ArithmeticIncidence.md) to whole products.

Suppose gcd(fᵢ,gⱼ) divides D(n−i+j) for 0 ≤ i ≤ n and 0 ≤ j ≤ m,
and every fᵢ is positive. Then the gcd of the two products divides
the product of D(0) through D(n+m), using each diagonal once.
For each prime, take a term with the largest valuation in either list.
Its pairwise gcds with the opposite list capture every copy of that
prime in the opposite product. Those pairs have distinct diagonals.
The Std proof uses divisors ordered by divisibility to implement this
argument without a factorization library.

For odd x and positive t and r, take fᵢ = x + 2^t r i and gⱼ = T^t(fⱼ)
using the same progression even when the lengths differ. Set A = 3
raised to the number of odd steps from x in t steps, C = 2^t T^t(x) − Ax
and B = A 2^t r. Then 2^t gⱼ − A fᵢ = C + B(j−i).
The theorem cylinder_bound uses the absolute values of these factors.
They are all positive since 0 < C < B.

For one run of odd inputs, alternating splits the states by index parity.
Only odd gaps d occur, with factors 3^d − 2^d from
[WaveSupport](../WaveSupport.lean). This controls shared multiplicities
even when different pairs supply them. The same gap calculation works
on paper for the mirror by shifting x by −1. For +5 a factor of 5
enters the correction. The result excludes neither cycles nor escape.
Can a single orbit force significant overlap between the two products?
