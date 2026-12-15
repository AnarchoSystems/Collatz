# A polynomial window and simultaneous ternary bias for a missing basin

**Paper proof, elementary.** The accompanying [Lean module](../PrefixMass.lean)
certifies the empirical prefix inequality only. The remaining estimates
are on paper. This sharpens the cutoff in
[PR 205 §4](https://github.com/AnarchoSystems/Collatz/pull/205) without
using its Fourier inputs or a predecessor lower bound.

Let T halve evens and send odd x to (3x+1)/2. Suppose S is a nonempty
set of positive integers, closed under T, with least element N≥65536.
Think of all starts missing 1, or one competing component. The threshold
in that application follows by strong induction from
[Core](../Core.lean), descentOK_sound and small_65536. Write

    B(X) = # {x in S : x≤X},        H(X) = Σ_{x in S, x≤X} 1/x,
    C(X) = Σ_{x in S, x≤X} (3·1_{x≡2 mod 3} − 1)/x.

## Conclusions

1. Some U ≪ N^(199/104) has C(U) ≥ 0.0025/N. In fact there is
   an interval (U/4096,U] with imbalance ≥ 0.001/N.
2. There is also a t between N and O(N^(30/11)) where the following
   holds. Take the members of S in (t/2,t]. At least half of them
   have the following property **simultaneously for all r≥1**.
   Stop immediately after the r-th odd shortcut and call the endpoint y.
   Then N≤y≤1.501^r t and

       3^r · #{z in S : z≤y, z≡y mod 3^r} / B(y)
           ≥ 1.054^r / (16 r(r+1)).                                 (1)

   At a common upper cutoff for each parity prefix instead of the
   actual endpoint, the factor r(r+1) can be removed. The favorable
   halves need not coincide.

For example, put r=floor(η log₃ N) for any fixed 0<η<1. The modulus
q=3^r is at most y^η and the relative concentration in (1) is at
least q^0.047 for large N, since 3^0.047<1.054. This tests the
distribution **within S**. Estimates for the absolute difference
from the ambient frequency, as in PR 205, can be small at the same
time. For q very large compared with y, (1) is of little interest.

## Choosing the scale

Fix α in {0.5,0.99}, put p=1+α and take an integer t maximizing
H(t)/t^α. This exists since H(t)≤1+log t and is positive somewhere.
It gives, for all real Y>0,

    H(Y) ≤ (Y/t)^α H(t),       B(Y) ≤ (Y/t)^p tH(t),
    M := B(t)−B(t/2) ≥ (1−2^(−α)) tH(t)/2 ≥ tH(t)/8.                (2)

The last line uses the harmonic mass of the upper half.
Also tH(t)≥(t/N)^p by comparison with N.

Put U=(3t+1)/2. Odd x in S through t inject into the class 2 mod 3
through U. Even x in S through t inject by halving into S through
t/2. Also 2/x = 3/(T(x)−1/2) for odd x. The loss from replacing the
last denominator by T(x) is at most 3 H(U)/(2N−1). Accordingly
the direct bound with this correction is

    C(U) ≥ [2−2^(−α)−(1+3/(2N−1))(1.5+1/(2N))^α] H(t).             (3)

For α=0.99 the bracket exceeds 0.0025 at N=65536 and increases
thereafter (the fractional powers can be checked by raising rational
bounds to power 100). Subtracting C(U/4096) costs at most
2(1.501/4096)^0.99 H(t) < 0.001 H(t). Since H(t)≥1/N, it remains
to locate t.

## First descents bound the maximizing scale

Put n=ceil(log₂ t), Z=t/n^10. Work at large t. For starts counted
by M, consider the first visit y≤Z by time n, if any. At its date j
write a for the number of odd steps and L=3^a/2^j. Then

    Z/2 < y ≤ Z,           y = Lx + E,            0 ≤ E ≤ j/2.

Indeed each odd addition of 1/2 is multiplied by a suffix slope
at most one: the suffix ends at a running minimum and the additive
terms are nonnegative. Thus L≥Z/(4t) for large t. At fixed j,a,y
the possible x lie in an interval of length ≤2nt/Z. Summing over
j,a and y in S bounds the number entering by

    O(n³(t/Z) B(Z)) ≤ O(n³(Z/t)^α tH(t)) = o(tH(t)).                (4)

For the other starts every input through n steps is above Z. So

    Z < T^n(x) ≤ t · 3^a 2^(−n) exp(n/(3Z)),

where now a is the full odd count. Hence a≥n/log₂ 3−O(log n).
Each n-bit parity word occurs at most once through t since t≤2^n
and the parity coding is bijective modulo 2^n (adding 2^j flips
parity j with all earlier parities fixed). The binomial tail gives
O(t^0.95) starts since H₂(1/log₂ 3)<0.949956 for binary entropy H₂.
Together with (2) and (4),

    (t/N)^p ≤ tH(t) ≪ t^0.95,        t ≪ N^(p/(p−0.95)).

This gives both asserted exponents. The same proof allows replacement
of 0.95 by 0.947 using the retained-start result of
[interval compression §1](interval-compression.md): take the least
even n≥log₂ t and use the same barrier through 3n/2. Every prefix
of a surviving start has odd count at least its length divided by
log₂ 3 minus O(log n), within the allowed linear deficit. The two
stated bounds do not require this refinement.

## Relative concentration throughout one trajectory

Now take α=1/2. Give a parity word w of length k with r odd letters
reference mass

    P(w) = 0.354^(k−r) 0.646^r.

Let m(w) count members of the sample of size M with prefix w. For
at least half the sample every prefix satisfies m(w)≥M P(w)/2.
Indeed the first violating prefixes are prefix-free and their P
masses sum to at most one. This is the counting step in
Collatz.PrefixMass.maximal with u=354, v=646, d=2, z=M, at arbitrary
finite horizon. The infinite statement follows by monotonicity on
the finite sample. No stochastic model of the actual sample is used.

For any occupied w, its endpoints are distinct and in a common class
modulo 3^r by the affine identity on a parity cell. They lie in S
and are at most

    Y_w = t · 2^(−k) (3+1/N)^r,

since every odd input is at least N. Let B_w(Y) count S in that
class through Y. By (2), for the favorable prefixes

    3^r B_w(Y_w)/B(Y_w)
      ≥ 3^r (M/2) P(w) / ((Y_w/t)^p tH(t))
      ≥ (1/16) · E^(k−r) O^r,

where E=0.354·2^p>1 and O=0.646·3·(2/(3+1/N))^p>1.054.
Both numerical inequalities follow by squaring at N=65536.
Every trajectory has infinitely many odd steps, since positive
integers cannot halve indefinitely. This proves the prefix version.

To use actual y, fix r and take all words ending in their r-th odd
step. They are prefix-free. Within each such word order the sample
by increasing endpoint. Fewer than M P(w)/(2r(r+1)) members have
one-based rank below this number. Summing over words and r loses
at most half the sample. On the remainder B_w(y) is at least the
rank, and B(y)≤B(Y_w). The preceding estimate proves (1).

## Scope

All estimates apply equally to a cycle or escape. They require only
forward closure, so they cannot by themselves exploit full backward
closure of the missing basin. For the mirror, the odd image is 1 mod 3
and the loss in (3) can be dropped. In (4) the signed correction is
bounded in magnitude by (j/2) exp(O(n/Z)) by comparing suffix slopes
to the actual ratios before the first crossing. The same argument
for +5 changes the 1/N correction to 5/N, with the corresponding
residue class and a sufficiently large threshold. These controls
explain the limitation: to rule out the forced concentration one
needs more than forward persistence and rarity of initial descents.
