# When does a block force common divisors on one trajectory?

15 December 2026. [ForcedOverlap.lean](../ForcedOverlap.lean) gives a
lower bound complementary to the [sharp upper bound](sharp-cylinder.md).

Suppose the first N consecutive length-k blocks of a trajectory have
identical parity words. Write X_i = T^(ik)(x) for their N+1 boundaries,
so B X_(i+1) = A X_i + C with B = 2^k and A = 3^a. Take any positive
odd d with A ≡ B mod d and gcd(d,C) = 1. For all e ≥ 0,

    X_j ≡ X_i mod d^e   iff   j ≡ i mod d^e.

Thus any d^e consecutive boundaries visit every residue exactly once.
In particular d^e divides the gcd of the products of any two such
windows, including disjoint windows when 2d^e ≤ N+1. These are Std
theorems boundaries, visit and forced. No primality or abc input.

The arithmetic is a version of lifting the exponent. Put
G_n = sum_{i<n} A^i B^(n−1−i). Then
B^n(X_n−X_0) = G_n ((A−B)X_0+C). The last factor is a unit modulo d.
The proof of spacing shows d^e divides G_n iff it divides n. After
ordering A ≥ B, expansion to first order in A−B gives
2B² G_d ≡ 2d B^(d+1) mod d². Hence G_d/d is a unit, even for
composite d. The identity G_(dm) = G_d G_m(A^d,B^d) gives induction.
The algebraic argument also applies to the mirror by negating states
on paper. Changing the sign preserves the unit test.

For the word odd-even-even, A=3, B=8 and C=1, take d=5.
Direct integer iteration for ten copies gives the following checks.
The starts solve 5x ≡ b mod 2^30 for translation b.

| b | start | boundary indices below ten divisible by five |
|---|---:|---|
| +1 | 214748365 | 0, 5 |
| −1 | 858993459 | 2, 7 |
| +5 | 1 | none |
| +7 | 429496731 | 1, 6 |

For +5 the correction equals five and the boundary stays at one.
For any closed lap the identity C=(B−A)X_0 prevents using d>1
on that whole lap, including the ordinary lap through 1 and mirror
laps through 5 and 17. On escape there is no guarantee of long
repetitions. An all-odd word has A−B=C, so it supplies no such d
either. Can different words with compatible residues force the same
conclusion without identical copies?
