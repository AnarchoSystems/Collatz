# Signed digit weights at almost every odd step

**Paper argument conditional on an external estimate (PR #182).** No Lean.
The submission's finite checks were not reproduced here. They covered
560960 residue tests of (5), using sparse starts with gaps in [256,511]
and clocks below 32.

Take positive odd integers with 2^(v_i) y_(i+1) = 3y_i + q, where v_i ≥ 1
and q is a fixed odd number (q = 1 is the ordinary map). Put
L_i = 1 + log₂ y_i. Write s₂ for the binary nonadjacent-form (NAF) weight
and s₃ for the balanced-ternary weight. Both count nonzero digits.

## Statement

Assume input (2) below. For b ∈ {2,3} and every ε > 0,

    Σ_{0≤i<N} L_i^(1−ε) / s_b(y_i) ≪_{q,ε} N + L_0.               (1)

The constant is ineffective. No hypothesis is made on parity statistics or
on the maximal height.

* **Escape.** For every δ > 0, both weights are ≥ L_i^(1−δ) at a set of
  odd indices of density one. To see this, take ε = δ/2 in (1): a failing
  index has summand ≥ L_i^(δ/2), and L_i → ∞. So log s_b/log L → 1 in
  density. A zero limiting proportion of nonzero digits is still allowed.
* **Cycles.** Repeat the lap. The mean summand is bounded, so the fraction
  of indices with L_i ≥ H and a weight below L_i^(1−δ) is O(H^(−δ/2)).
* **Lags.** The same bounds hold for the number of disagreements at a
  fixed lag k ≥ 1 in the ordinary base-2 or base-3 numeral, with padded
  zeros (constant O(1+k)). Dropping boundary comparisons costs ≤ 2k. On
  escape, at density one, every lag 1 ≤ k ≤ L_i^(δ/4) has at least
  L_i^(1−δ) disagreements. So the numeral is at Hamming distance at least
  half that from every word of such a period, even when the period is
  chosen after seeing the numeral.

## Open input (2)

For (b,c) = (2,3) or (3,2), U ≥ 1 prime to b and m ≥ 1, let
F_a(U) = #{1 ≤ h ≤ m : ‖U c^a / b^h‖ ≥ 1/144}, where 1/144 = 1/(4b²c²).
The input is that, uniformly in U,

    Σ_{0≤a<m} 1/F_a(U) ≪_η m^η   for every η > 0.                 (2)

It is equation (2) of the Davis project note on powers with few digit
changes (an Erdős #1146 expansion). That note is a written proof using
the S-adic Subspace Theorem and an exponential-moment count of scales,
and it has not been independently reviewed. It is not replayed here. The
uniformity in U is essential.

Related: Liu's digit-change count, and rStation paper 272, Theorems D and
E (a square-root binary limsup on escape via simultaneous gaps). The new
idea is to use many disjoint high parts above gaps of one dyadic size, so
that the gap shields them from the affine correction. No effective
improvement is claimed.

## 1. Two orientations

Read the segment forward for b = 2 and backward for b = 3, with states x_j.
The reversed edge is 3x' = 2^v x − q. Let W_j be the accumulated edge
cost, with W_0 = 0. Let z_j = P x_j, where P = 1 for weights and
P = b^k − 1 for lag k. Then

    b^(D_j) z_j = c^(A_j) z_0 + E_j,                              (3)

with (A_j, D_j) = (j, W_j) for b = 2 and (W_j, j) for b = 3. Here A_j
increases strictly, A_j, D_j ≤ W_j and |E_j| ≤ P|q| j 6^(W_j).

Represent z = Σ d_p b^p with |d_p| ≤ b−1. These are the signed digits, or
for lag k the difference of the shifted and unshifted ordinary
expansions. Let s count the nonzero d_p. The top position plus one is
≍ L (constants may depend on k), because NAF and balanced ternary leading
digits dominate the tail.

## 2. Protected high parts

Add a sentinel −1 below the occupied positions of z_0. The gaps G sum to
the top position plus one, so some dyadic class R ≤ G < 2R has J members
with

    J R ≫ L'_0 / log(2L'_0),   L'_0 = 1 + log₂ x_0.                (4)

At the upper end p of each such gap, z_0 = b^p U_p + w_p with
|w_p| ≤ b^(p−R+1), U_p > 0 prime to b, and p ≥ R − 1. If R is bounded,
s ≥ J already gives the one-row estimate.

For R ≥ R_0(P,q), let m = floor(R/8) and use the rows with W_j < m. For
1 ≤ h ≤ m,

    |z_j/b^(p−D_j+h) − U_p c^(A_j)/b^h| ≤ (1+P|q|m) 6^m 2^(1−R) < 1/288.   (5)

So every h counted by F_(A_j)(U_p) puts z_j/b^l, with l = p − D_j + h, at
distance ≥ 1/288 from an integer. This forces a nonzero digit in
[l−10, l), since otherwise the lower tail is < b^(−10). The ranges are
disjoint in p because m + 10 < R, so 10 s(z_j) ≥ Σ_p F_(A_j)(U_p). By
Cauchy–Schwarz, 1/s(z_j) ≤ (10/J²) Σ_p 1/F_(A_j)(U_p). Since the clocks
A_j < m are distinct, (2) gives

    Σ_{W_j<m} 1/s(z_j) ≪_η m^η / J.                               (6)

On these rows L_j ≤ C_q L'_0. Multiply by (L'_0)^(1−ε), use (4) and
take η = ε/2. The block costs ≪_ε R.                               (7)

## 3. Covering

Take maximal consecutive blocks of rows with W_j < m and restart at the
first excluded row. Each completed block, including its exit edge, uses
edge cost ≥ m ≫ R, and these edge sets are disjoint. Bounded-R singletons
cost O(1). The last block has R = O(max log height). Forward,
Σ v_i ≤ log₂ y_0 + (N−1) log₂(3+|q|), and the maximal log height is
O_q(N + L_0). Summing (7) gives (1). No bound on a jump leaving a block is
needed.

For lags: if k > L'_0, use a singleton of cost O(k). Otherwise (5) holds
for R ≥ C_q(1+k), and all other constants are independent of k. On a
dyadic range H ≤ L < 2H, summing (1) with ε = δ/4 over k ≤ (2H)^(δ/4)
bounds the failures by O((N+L_0) H^(−δ/4)).

## Controls and open questions

* **Mirror and +5.** The argument uses only a fixed odd q, so both
  pass. No map is separated.
* **Cycles and escape.** Only density statements. Large weights in both
  bases do not force descent, and neither is excluded.
* **Open.** Verify input (2). Does the drift of the orbit restrict which
  digit positions carry the weight? Compare
  [mixed-numerals](mixed-numerals.md) (balanced-ternary weight of small
  values) and [flat-complexity](flat-complexity.md) (periodic substrings
  under local zero drift).
