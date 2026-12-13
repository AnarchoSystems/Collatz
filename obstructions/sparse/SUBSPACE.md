# Several rises with only one free cofactor

This continues [the single-rise calculation](DIOPHANTINE.md). There
is a bound for any fixed number of changes, including changes at
positions chosen after seeing the orbit. The constants depend on the
number of changes. This leaves both general cycles and escape open.

## What Lean checked

Use the shortcut map T, with one halving included in an odd step.
For positive n write n+1 = 2^a m with m odd and m ≤ 2^h. Count a
turn at i if the steps at i and i+1 have different parity.

* [SparseOrbit.lean](SparseOrbit.lean), `rises`. For fixed D,r
  with r positive there is B such that if there are at most D turns at
  indices 0 through a+T−1, then

      r T ≤ a + (r+1) h + B.

  Thus after the first rise, all the following runs together get one
  copy of h, with an arbitrarily small fractional allowance on a+h.
  This statement uses `Sparse.Subspace`. The bound is uniform in
  every intermediate odd cofactor.
* `shadowing` allows a reference sequence in [0,M]. Charge one error at
  i if its parity disagrees with the positive orbit or its next value
  differs from the minus-map step. At most D errors in t steps imply
  r t ≤ (r+1) h + B when n plus the initial reference is at most 2^h.
  Here B can depend on M,D,r. With the reference equal to the mirror
  cycle of 5 the leading constant 1 is sharp by `sharp`. The start
  2^h−5 with h ≥ 3 agrees for h steps without any errors.
* [SparseConsequences.lean](SparseConsequences.lean), `late`.
  For each fixed n > 0, M and D, every sufficiently late interval
  [k,2k) has more than D errors against **every** such reference.
  Indeed T^k(n)+M ≤ 2^floor(3k/4) eventually, and r = 4 suffices.
  In particular the number of parity changes on these intervals
  tends to infinity. The reference given by the current parity
  stays at the mirror fixed point 0 or 1 until each turn.
* `mirror_late_fails` verifies that the analogous statement for the
  minus map fails on 5. The value 5 tracks its own orbit forever.
  The plus proof uses the positive sum of state and reference.
  For two minus orbits the corresponding difference can vanish.
* `cycles` also uses the explicit hypothesis `Diophantine.ABC 9 A`
  from the [abc manuscript, Theorem A](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
  For each fixed D there is an upper bound on the period of a
  positive cycle with at most D turns per period. If the period
  is k and it contains o odd steps, set d = 2^k−3^o > 0.
  For any point x on the cycle, d x ≤ 3^k. Applying abc to
  3^o+d = 2^k gives x^10 ≤ A 6^10 2^(7k). This limits the input
  height to 0.7k plus a constant. The preceding turns estimate
  with a = 0 and r = 4 forces k to be bounded. This argument
  supplies no practical enumeration limit.

## The external theorem and its precise role

The exceptional-set issue in
[Vojta's proposed inequality, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)
suggested using linear forms. For this part an established result
suffices. Here is the paper-and-pencil derivation of the exact
`Subspace` input in [Sparse.lean](Sparse.lean) from
[Schlickewei's p-adic Subspace Theorem, Evertse notes, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1).
The external theorem and this specialization are **not formalized**
in this project. Lean checks the subsequent implications.

Fix the dimension s ≤ n, positive q and a nonzero integer coefficient
in each position, of absolute value at most K. There are finitely many
such choices. Write X_i = u_i 3^j_i with 1 ≤ u_i ≤ 2^b, j_i ≤ t
and b ≤ t. All u_i after the first are powers of 2. Let
F = sum c_i X_i be nonzero and divisible by 2^k.

Use the coordinate forms at infinity and 3. At 2 replace the first
coordinate form by F. Independence follows from c_1 ≠ 0. In the
product of absolute values over these places every later coordinate
contributes 1. The first contributes at most u_1 2^(−k), so the
whole product is at most 2^(b−k). Dividing all coordinates by their
gcd cannot increase this product, since the product of the three
absolute values of a positive integer is at least 1.

When q(k−b) > 4t, the product is less than 2^(−4t/q).
The primitive maximum norm is at most 6^t, so the theorem applies
with exponent 1/q. In dimension one the primitive product is at least
1/|c_1|, so enlarge the constant B to exclude this case. Dimension
zero cannot have F nonzero. In larger dimensions choose one rational
hyperplane containing each exceptional subspace and clear denominators.
A single B bounds all their integer coefficients for the finitely many
choices above. Enlarging B in q(k−b) > 4t+B only narrows the test.

The Lean proof `sparse` removes these exceptions by induction.
Given a relation sum a_i X_i = 0 with a_p nonzero, replace c_i by
a_p c_i − c_p a_i. This multiplies F by a nonzero integer, preserves
its divisibility and deletes at least the pivot. The coefficient
bound increases but the dimension drops. If the free coordinate
disappears, the remaining coordinates are all supported on 2 and 3.

*Derivation checked (Claude, 2026-12-13)* against the statement of
Theorem 1.1 in the Evertse notes (r = n ≥ 2 forms per place in general
position, product over S = {∞,2,3} at most C‖x‖^(r−n−δ) for primitive
x, finitely many proper rational subspaces). The checks were:
independence at 2 from c_1 ≠ 0; the product bound 2^(b−k), including
|u_1 3^(j_1)|_3 ≤ 3^(−j_1); invariance under the gcd, since
g·|g|_2·|g|_3 ≥ 1; C = 1 and δ = 1/q, because ‖x‖ ≤ 6^t and
6^(−t/q) > 2^(−4t/q); exceptional subspaces depending only on (s, c, q)
and not on t, b, k; and the separate case s = 1. The Lean
`Sparse.Subspace` matches this, with rows paired to the terms and the
relation on the values u·3^j.

## Can the release's sharp higher abc replace `Subspace`?

Assessment (Claude, 2026-12-13, on paper). `higher_abc_int` in
[HigherAbc.lean](../../optional/oai-abc/HigherAbc.lean) is checked from
the openai/math release with standard axioms only. Apply it to the
tuple (c_1 X_1, …, c_s X_s, −F) with n = s, after dividing by the gcd g.
Every prime factor of an entry other than the first and last divides
6·K!. The odd part of the first entry adds at most K·u_1/2^v, where
v = v_2(g) ≤ v_2(c_1 u_1), and u_1 ≤ 2^b. The odd part of the last entry
adds at most |F|/(g 2^(k−v)). The two factors 2^v cancel. Since max ≥ |F|/g and
log(|F|/g) ≤ t·log 6 + O(log(sK)) + b, the conclusion becomes

    (1+ε)(k − b) ≤ ε·(t log 6 + b) + C(s, K, ε),

which is the inequality q(k−b) ≤ 4t + B of `Subspace` for ε about 1/q.
Unlike `Subspace`, it comes with **no** list of exceptional hyperplanes,
only one exceptional hypersurface P(n, ε) = 0 in the first n entries.

This does not replace `Subspace`, for two exact reasons.

* For s = 2 (one rise, three-term sums) P = 1, but this is the
  classical abc case. The project already uses it as
  `Diophantine.ABC`, which the release discharges (Bridge.lean).
  Nothing new follows.
* For s ≥ 3, P is a nonconstant homogeneous polynomial depending on
  n and ε. The Lean elimination `sparse` uses *linear* relations: a
  relation with a nonzero pivot coefficient removes one term and keeps
  2^k ∣ F. A polynomial relation P(c_1 X_1, …) = 0 cannot be substituted
  in this way. Ruling out points with all but one coordinate in a
  bounded multiple of the {2,3}-units on a hypersurface is a
  Laurent / Evertse–Schlickewei–Schmidt statement. Its proof uses the
  Subspace Theorem, so this route gains nothing.

Neither merging terms nor scaling (P is homogeneous) moves the points
off the hypersurface. A replacement would need a version of Theorem B
whose exceptional set is a finite union of linear subspaces, or a
direct check that the release's P vanishes on no such orbit vector.
The release does not provide either.

## How the orbit produces the vector

Add the reference to the current positive state to get z_i.
With p_i the actual parity bit, write

    2 z_(i+1) = 3^p_i z_i + c_i.

The correction vanishes on an agreement and has absolute value at
most 3M+1 otherwise. Unrolling k steps gives the first coordinate
3^o z_0 and one term c_i 2^i 3^(number of later odd steps) for each
nonzero correction. The sum is 2^k z_k, strictly positive.

For prefixes k ≤ t let b be the maximum of the initial bit bound h
and the earlier correction positions. Assuming h ≤ t, the estimate
gives q k ≤ q b + 4t+B. Apply it just before each new correction
and at the endpoint. There are at most D+1 applications. Taking
q = 4(r+1)(D+1) gives the result. If h > t the conclusion is immediate.

## Why grouping arbitrary stretches did not close the gap

[Grouping.lean](../overlap/Grouping.lean) studies the usual unshifted
affine offset C of a block of length t and o odd steps,

    2^t T^t(x) = 3^o x + C.

For o > 0, C is a sum of powers of 2 times descending powers of 3.
Only its last term survives modulo 3. Removing the initial halvings
strips every factor of 2 from C, leaving at least 3^(o−1) from the
first odd step. Give an all-even block weight 1. The product of
weights over J blocks is at least 3^(total odd count)/3^J.

On a hypothetical nonrepeating orbit, `Growth.expanding_suffix`
supplies a suffix where every positive length t has multiplier
greater than one. Thus `Grouping.obstruction` gives a product
strictly above 2^t/3^J for **every** partition of each such prefix.
This defeats the direct attempt to get exponential savings by
charging the full parts of the offsets coprime to 6 at fixed J.

Even counting distinct primes can be expensive. If C divides a
power of R and o > 0, `Grouping.radical` uses abc to give

    2^(t(q+1)) ≤ B (6xR)^(q+1) 3^t (x+1).

Take R to be the radical of C. For fixed x and abc available for
every positive q, its base-two logarithm divided by t has lower
limit at least 1. This last result concerns a single full prefix.
It does not rule out savings from prime factors shared across
multiple blocks or from an alternative choice of linear forms.
