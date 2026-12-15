# Signed digits at almost every odd step, without a height hypothesis

**Paper argument using an external preprint estimate.** Suppose
2^v_i y_(i+1) = 3 y_i + q on positive odd integers, v_i ≥ 1 and q
fixed odd. In particular take q=1. Put L_i = 1 + log₂ y_i.
Use s₂ for binary nonadjacent form weight and s₃ for balanced ternary
weight, counting nonzero digits. For either base and every ε>0,

    Σ_{0≤i<N} L_i^(1−ε) / s_b(y_i)  ≪_{q,ε}  N + L_0.             (1)

No assumption on the distribution of parities or the size of the
largest input is required. The constant is ineffective.

* On any escape, for every δ>0 both weights are at least L_i^(1−δ)
  simultaneously at a set of odd indices of natural density one.
  Thus log s_b(y_i) / log L_i tends to one in density. This allows
  zero limiting proportion of nonzero digits within each numeral.
* On every positive cycle the mean of the summand is bounded by the
  same constant. In particular the fraction of indices with L_i ≥ H
  and either weight below L_i^(1−δ) is O_{q,δ}(H^(−δ/2)).
* The same conclusions apply to the number of disagreements at
  any fixed positive lag k in ordinary binary or ternary digits,
  counting also comparisons with exterior zeros. Constants may
  depend on k. Deleting the boundary comparisons loses at most 2k.

The density claims follow by using ε=δ/2 in (1), since every fixed
height is eventually exceeded on escape. For cycles repeat the lap
arbitrarily many times. The conclusions also hold for the mirror
and +5, hence do not distinguish the conjecture. They impose no
ordering on the high-weight dates beyond the interval estimate.

## Input and relation to earlier bounds

Use the **uniform multiplier** version of
[How many powers have few digit changes?, equation (2)](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/reciprocals/),
from the Cinna Davis / OpenAI Codex project. For (b,c)=(2,3) or
(3,2), a positive integer U prime to b, and m≥1, set

    F_a(U) = #{1 ≤ h ≤ m : || U c^a / b^h || ≥ 1/144}.

Here the double bars mean distance to the nearest integer. Then

    Σ_{0≤a<m} 1/F_a(U) ≪_η m^η     for every η>0.                (2)

The cutoff is 1/(4 b² c²). The first position always contributes.
Uniformity in U is essential. The cited argument uses the S-adic
Subspace Theorem to control simultaneous near-integer intervals,
then estimates the exponential moment of the number of scales
with many recent intervals. The source labels this a written proof
without independent review. This note takes (2) as an input. Neither
it nor the transfer below has a Lean certificate here.

[Liu's digit-change count](https://aixiv.online/abs/2612.03224)
suggests following a binary gap while its lower end moves upward.
[Signed Digit Escape, Theorems D and E](https://rstation.ai/problems/collatz/papers/272)
uses simultaneous gap bounds and obtains, in particular, a square-root
binary limsup on escape. Here we use many disjoint high parts **above**
gaps of a common size. The gap protects the low digits of the high
part from the affine correction. This allows a reciprocal estimate
over many dates, even when the division exponents are very uneven.
There is no claim of an effective improvement at finite heights.

## Two orientations

Work on a segment of N states. Write x_j for its states read forward
in binary and backward in ternary, locally renumbering from any
chosen start. The cost of an edge is its original v. Let W_j be
accumulated cost with W_0=0. For the signed weights take z_j=x_j.
For lag k take z_j=(b^k−1)x_j. Then

    b^D_j z_j = c^A_j z_0 + E_j,
    (A_j,D_j) = (j,W_j) in binary, (W_j,j) in ternary.           (3)

Indeed the reversed edge is 3x' = 2^v x − q. In both cases A_j
increases strictly and A_j,D_j ≤ W_j. With z_j=P x_j, the j additive
terms have individual magnitude at most P|q| b^D_j c^A_j, by
expanding the edges. Thus |E_j| ≤ P|q| j 6^W_j.

Write z as Σ d_p b^p with |d_p| ≤ b−1. For the first case these
are the signed digits. For the second use the difference between
the shifted ordinary expansion and the unshifted one. Let s count
the nonzero coefficients. In each case the largest occupied position
plus one is comparable to L=1+log₂ x, with constants allowed to
depend on k. Indeed it is at least log_b z by geometric summation.
For the upper bound the leading digit dominates the lower tail by
at least half its place value for balanced ternary and for binary
NAF (no adjacent nonzeros). For the difference use the shifted length.

## A group of protected high parts

At x_0 sort the occupied positions increasingly and adjoin the
sentinel −1 below them. The successive distances G sum to the top
position plus one. Some dyadic class R ≤ G < 2R has J members with

    J R ≫ L_0' / log(2 L_0'),      L_0' = 1 + log₂ x_0.           (4)

This follows by summing over O(log(2 L_0')) classes. Their upper
positions p differ by at least R. At each such p,

    z_0 = b^p U_p + w_p,      |w_p| ≤ b^(p−R+1).

The high part U_p is positive and prime to b: its bottom coefficient
is nonzero of magnitude below b, and its leading coefficient wins
over all lower ones. Also p ≥ R−1. If R is bounded, s≥J already
suffices for a one-row estimate below.

For R sufficiently large depending only on P,q take m=⌊R/8⌋.
Use rows with W_j<m. From (3), for 1≤h≤m,

    | z_j / b^(p−D_j+h) − U_p c^A_j / b^h |
       ≤ (1+P|q|m) 6^m 2^(1−R) < 1/288.                         (5)

Thus every test counted by F_(A_j)(U_p) yields distance at least
1/288 from an integer for z_j divided by b^l, l=p−D_j+h.
There must be a nonzero coefficient at some position in [l−10,l).
Otherwise the whole lower tail contributes less than b^(−10).
The tested ranges [p−D_j+1−10,p−D_j+m) are disjoint for different
p because m+10<R. Each nonzero coefficient pays for at most ten h.
Consequently

    10 s(z_j) ≥ Σ_p F_(A_j)(U_p).

Here s(z_j) refers to the specified representation. Taking reciprocals,
Cauchy's inequality gives 1/s(z_j) ≤ (10/J²) Σ_p 1/F_(A_j)(U_p).
By (2) and the distinct clocks 0≤A_j<m,

    Σ_{j: W_j<m} 1/s(z_j) ≪_η m^η / J.                           (6)

For these rows 1+log₂ x_j ≤ C_q L_0', since each step grows by at
most a fixed factor times 2^v, W_j<m and R=O(L_0'). Take 0<ε<1,
which suffices by monotonicity. Multiply (6) by O((L_0')^(1−ε)),
use (4), and choose η=ε/2. The total weighted cost is

    ≪ R log(2 L_0') (L_0')^(−ε/2) ≪_ε R.                        (7)

For bounded R use only the starting row: (4) and s≥J give the
same conclusion. No bound on a jump that leaves the block was used.

## Covering without losing a factor at large jumps

Begin at the first state in the chosen orientation. In the large-R
case take all consecutive rows with W_j<m, then restart at the
first excluded row. Every completed block, including the edge to
its next start, consumes at least m ≫ R units of edge cost.
These sets of edges are disjoint. Bounded-R singletons cost O(1)
each. There is at most one unfinished last block. Its R is bounded
by a constant times the maximum log height on the segment.

In the original forward direction the total edge cost satisfies

    Σ v_i = log₂(y_0/y_(N−1)) + Σ log₂(3+q/y_i)
          ≤ log₂ y_0 + (N−1) log₂(3+|q|),

with sums over the N−1 internal edges. The maximum log height is
also O_q(N+L_0), by dropping the divisions in forward time. Thus
(7) summed over the blocks gives (1) in either orientation.

## Short periods can even be chosen after seeing the numeral

For 0<δ<1, on escape at density one in odd time, each ordinary
numeral in bases 2 and 3 has at least L_i^(1−δ) internal disagreements
at **every** lag 1 ≤ k ≤ L_i^(δ/4). In particular it differs in at
least half that many places from any word of any such period, since
one edit can affect at most two comparisons for a given lag.

Indeed (1) for padded lag counts holds with constant O_{q,ε}(1+k).
To see this, the top position plus one is O(L_0'+k) and at least
a constant times L_0'. If k>L_0' use a singleton of cost O(k).
Otherwise (4) has absolute constants and (5) holds for R≥C_q(1+k).
Smaller R costs O_{q,ε}(1+k) for a singleton by (4). All other
estimates then have constants independent of k.

On a dyadic range H≤L_i<2H, failure for one such k implies padded
count ≤ C H^(1−δ) for large H, since 2k is negligible. Use (1) with
ε=δ/4 and sum over k ≤ (2H)^(δ/4). The number of failures in this
range is O_{q,δ}((N+L_0) H^(−δ/4)). Summation over dyadic H above
any large threshold and escape below that threshold prove the claim.

## Checks and remaining question

Local integer tests covered 560960 contributing residue tests in
(5) and their signed-digit witnesses, using both signs, 80 sparse
starting values per base with four gaps in [256,511], and clocks
below 32. Binary edges were followed forward, ternary edges along
chosen valid odd predecessors. These finite checks do not test the
asymptotic estimate (2).

Does the drift of the odd trajectory impose any restriction on
**which** digit positions carry this complexity? Neither (1) nor
large weights in both bases alone force a drop in height.
