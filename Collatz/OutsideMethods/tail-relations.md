# Exact threshold for equal sums on expanding triples

Paper proof, 16 December 2026. Continue the [seven-term argument](../updates/triple-carries.md).
The following result applies even to arbitrarily long finite prefixes.
It makes no existence assumption about infinite survivors.

Suppose 8u_(i+1) = 9u_i + e_i with positive integer u and bits e.
There is an absolute index N such that among the available states
with indices ≥ N the following hold.

* Equal sums of h ≤ 16 terms have identical index multisets.
* At h = 17 every nontrivial equality, up to swapping sides, is

      8u_(i+1) + 9u_j = 9u_i + 8u_(j+1),    e_i = e_j,  i ≠ j.

  Thus four consecutive tail states suffice to force a collision.

For each fixed h there is also a complete rule beyond N(h). Write P
for the polynomial of signed multiplicities, with actual indices as
exponents. Equality holds exactly if P = (8X−9)Q in Z[X] and
the coefficients of Q dotted with the digits give zero. This includes
P = 0. For the original odd triple boundaries x_i = 2u_i−5 the same
balanced equalities hold. The onset here may be very large. The
earlier B_7 result works from index zero on infinite survivors.

## Uniform separation

Put r = 9/8. Among sums of at most L signed powers r^j, j ≥ 0,
all nonzero values have magnitude ≥ c(L) > 0. Otherwise take a
sequence tending to zero through nonzero values. Pass to fixed signs,
fixed number of terms and descending exponents. Each consecutive gap
can be made constant or tending to infinity on one subsequence.
The first cluster up to the first growing gap, normalized by its
largest power, has constant value. All later terms divided by that
power tend to zero. Hence the first cluster sums to zero exactly.
Remove it and repeat. This contradicts nonzero values, also when
there was only one cluster.

Extend a finite string by zero digits for purposes of real evaluation.
Then A = u_0 + sum e_j r^(−j−1)/8 ≥ 1 and
0 ≤ A r^i − u_i ≤ 1 by the geometric series. An equality therefore
gives |A P(r)| ≤ h. If all exponents are ≥ N and r^N c(2h) > h,
factoring off X^N forces P(r) = 0. Gauss's lemma gives the asserted
integer quotient since 8X−9 is primitive. Substitution of the
recurrence now proves both directions of the digit test. No digit
past the last transition is used.

## Why seventeen

Balance gives Q(1) = 0. A nonzero Q has both signs. Split its
coefficient list into consecutive runs of the same strict sign,
with zeros breaking runs. In (8X−9)Q the absolute coefficient sums
of different runs add exactly. Where neighboring opposite runs
overlap, their contributions have the same sign. Each run costs
at least 9 at its first position and 8 just after its last, hence
at least 17. Equality requires both endpoint magnitudes one and
zero interior contributions. A run of length ≥ 2 would then require
its second coefficient to have magnitude 8/9. Thus total cost ≤ 34
forces exactly two unit monomials of opposite sign. This proves
both assertions, including adjacent i,j.

## Scope and adversaries

The proof works for bounded signed digits and any fixed nonzero A
with onset depending on the error and |A|. For fixed odd b in
3x+b use u=(x+5b)/2 and digits b e. The mirror fixed triples at
5 and 7 have A=0 and fail separation. The +5 cycle through 5
leaves the odd-boundary model. The wider three-word model with
u=x+3 and digits 2,4,7 has the same threshold with five consecutive
tail states sufficient. No cycle or escape is excluded outside the
hypotheses. The sharp threshold shows why simply extending distinct
sums to order 17 cannot contradict survival.
