# Moving binary forms on a Collatz trajectory

Active lead from the [tensor investigation](../obstructions/tensors/README.md).
The source is [The abc conjecture, Theorem B](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
family 383. Treat it as an external hypothesis. The following application
is a paper argument pending Lean verification of the reduction.

For r≥2 positions i≤N with distinct cumulative odd counts, put
A_i=3^a_i, D_i=2^i, C_i=D_i x_i−A_i x. Select the squarefree form

    F(X,Y) = Y ∏ (A_i X + C_i Y).

A difference of odd counts forces a positive segment correction, so
C_i/A_i strictly increases between these cuts. All odd input positions
qualify. The extra Y contributes a mark at infinity at no finite cost.
The coefficients of each factor are bounded by 6^(N+1) by affine_error.
Theorem B over Q, degree r+1, η=1/2, gives for some fixed K_r

    x^(2r−3) ≤ (6^(N+1))^K_r · (2R)^2,

where every prime dividing any selected x_i divides R. Indeed the
coefficient height is bounded by the sum of log(A_i+C_i), and evaluating
at (x:1) gives ∏ 2^i x_i. Removing content can only reduce the prime
support. Only the distinct primes in the UNION count. The crucial
uniformity is that K_r is independent of the positions, x and the word.

For d≥2 set r=2d. If every selected state has rad(x_i)^d ≤ x_i^(d−1),
take R=∏rad(x_i) and use x_i≤2^N x. Raising the last display to d
leaves a factor x^d on the left. Thus log x ≤ O_d(N+1). For a small
enough constant c_d there are fewer than 2d such odd inputs in the
first c_d log x steps of a large start. Along an escape this implies
zero density among odd inputs, using arbitrarily long fixed windows
and t≤2a+O(1) from x_t≤2^(2a−t)x. For cycles take windows around
the whole lap with large minimum. This still permits states with
mostly fresh primes. It does not yet distinguish the mirror or +b,
where normalized corrections are strictly decreasing or increasing
under the same choice of cuts.

Second probe. Use z_i=2x_i+1 instead. Then 2z_{i+1}=3^p z_i+1
for parity p. All positions, even successive halvings, have distinct
normalized intercepts. The same argument applies to the union of
prime divisors of z_i at arbitrary positions. The mirror has z=2x−1
and correction −1. For fixed +b use z=2x+b. The open question is
whether a counterexample must force a radical loss at many positions.
