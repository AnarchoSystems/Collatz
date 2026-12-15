# How little predecessor mass can a power-sized climb gain?

15 December 2026. **Paper argument with external preprint inputs.**
On an escaping orbit, predecessor sets are nested, and after the
first odd unit they have a fixed positive lower density under the
floor estimate below. Could a long ascent force a substantial gain?

[Weaver, paper 202, Theorem 1](https://rstation.ai/problems/collatz/papers/202/v1)
finds small gains in every fixed target tree for
2^s 3^k bounded by any fixed power of log X. We use a different
tradeoff. We allow k and s proportional to log X and treat **almost
every member** of a progression, losing a subpower factor in the
estimates. No common terminal target is required. The main device
is a deterministic bound on the number of endpoints that can be
revisited from below. It permits an absolute power error in passing
from binary words to infinite predecessor sets.

## Statement

Let T be the shortcut map, U the odd map and P(y) the set of positive
integer starts that visit y, including time zero. For odd y either
standard convention on steps gives the same P(y). Write d− and d+
for lower and upper natural density. Put c = 3/2. Uniformly for

    k ≥ 1,  s ≥ 2,  r = k+s ≤ 0.011 log₂ X,

take x in (X,2X] with 2^(s+1) 3^k dividing x+1. Then
u = U^s(x) = c^s(x+1)−1 and each step of the climb has valuation one.
For all but a vanishing fraction of these x, with F = exp(C √ln X)
for an absolute constant C,

    c^k ≪ X d−(P(x)) ≤ X d+(P(x)) ≤ F c^k,
    1   ≪ X d−(P(u) ∖ P(x)) ≤ X d+(P(u) ∖ P(x)) ≤ F.

Here and below the asymptotics concern X tending to infinity. In
particular k = floor(0.009 log₂ X), s = floor(0.002 log₂ X) give

* u/x = X^(0.0011699… + o(1)),
* x d−(P(x)) = X^(0.0052646… + o(1)),
* relative gain d+(P(u) ∖ P(x))/d−(P(x)) ≤ X^(−0.0052646… + o(1)).

The exact exponents are 0.002 log₂ c and ±0.009 log₂ c. This covers
floor(s/2) consecutive first doublings since each two steps exceed
a doubling and each single step falls short. It also bounds the
relative mass of the sibling 16x+5 by the same upper estimate.

Two analytic inputs are used. Neither is certified here.

1. The limiting odd first-landing law μ_B from
   [paper 102, Theorem 1 and §4](https://rstation.ai/problems/collatz/papers/102).
   For uniform odd starts in a remote octave, the first odd state ≤ B
   has limiting law μ_B (including a miss label). For any set A of
   finite labels,

       μ_B(A) ≤ exp(O(√ln B)) ( |A|/B + B^(−0.05) ).

   The cited exponent g exceeds 0.05. Only this upper bound and the
   existence of the limiting law enter the upper estimates.
2. The reciprocal floor d−(P(a)) ≫ 1/a for positive a prime to three,
   as in [paper 12, Theorem 1 with its stated inputs](https://rstation.ai/problems/collatz/papers/12).
   This is used only for the lower estimates.

## Removing late returns

Set L = floor(X^0.98), B = floor(X^1.02), J = floor(0.9 log₂ X).
The following simple observation works for any deterministic map.
Among states that reach [1,L] within J steps, at most (J+1)L
distinct states are reachable from [1,L]. Indeed for any such state
outside that interval, take the last low state before it. It is
among the last J states before the first positive return from that
low state. Each low state supplies just one such list.

For our map all but O((Y + 2^J) X^(−0.026)) integers in [1,Y],
Y ≤ B, reach [1,L] within J steps. Each J-bit parity word specifies
one residue modulo 2^J by successive binary lifting. More than
0.6J ones costs at most 2^(J H₂(0.6)) words by binary entropy,
where 0.9(1−H₂(0.6)) > 0.026. Otherwise the final value is at most

    B 3^(0.6J) / 2^J + (3/2)^J < L

for large X, by summing the affine corrections as a geometric
series. The first exponent is below 0.976.

All endpoints u are ≤ X^1.007 for large X and are distinct.
Discard those failing the J-step descent or reachable from [1,L].
This costs O(X^0.981 + (J+1)L) by the preceding two arguments.
With h = 2^(−s) 3^(−k) the progression size is Xh/2 + O(1)
and Xh ≥ X^(1−0.011 log₂ 3) > X^0.9825. Thus the loss is negligible.

No retained u is periodic, since its descent would give a low
ancestor. Every trajectory visits at most J+1 retained endpoints
since after its first one it soon reaches the low interval and
can visit none thereafter. This holds even on exceptional histories.

## A finite count at the signed residue

We give details to control first landings already close to the climb.
A label z odd in [1,B] starts a path. Observe a possible odd arrival
at shortcut time j ≤ J. Count arrivals congruent to −1 modulo 3^r.
For the bypass count also require that fewer than s odd steps have
occurred, or that the last s valuations are not all one. Write
V and W for the respective numbers of labels at this fixed time.
We claim, with polynomial factors in J suppressed,

    V/B ≪ poly(J) (2^(−r) + 2^J/B),
    W/B ≪ poly(J) (3^(−r) c^s + 2^J/B).

A parity specification through j starting and ending odd has t
odd transitions with gaps e_1,...,e_t summing to j. Its binary class
has modulus 2^(j+1). The affine multiplier is 3^t/2^j. For t < r
the arrival congruence, if soluble, therefore fixes the initial label
modulo 3^(r−t). For t ≥ r the last r transitions decide it. Thus we
can count with word weights 2^(−j) times 3^(−max(r−t,0)), imposing
compatibility on the last d = min(t,r) transitions. The rounding
cost over all classes divided by B is O(2^J/B). Time zero is included.

Compatibility is precisely integrality on reversing these d gaps
from −1. Indeed a reverse step divides by three after multiplying by
a power of two and subtracting one. Each known ternary digit pays
for one such step. Changing sign, start at v = 1 and reverse by

    v ↦ (2^e v + 1)/3.

The reverse path begins with l loops of gap one, 0 ≤ l ≤ d.
If l < d it leaves 1 and cannot return, since the reflected forward
odd map fixes 1 and uniquely recovers each edge. All subsequent
vertices are distinct positive odd integers. For a fixed total E
of the remaining a = d−l gaps the final vertex is at most

    (2^E / 3^a) ∏ (1 − 1/(3v))^(−1) ≪ (J+1) 2^E / 3^a,

where v ranges over the a newly created vertices. The logarithm of
the product is at most ∑ 1/v ≤ 1 + ln(J+1). Each final integer
determines the entire path by forward iteration. Multiplying the
count by 2^(−E) and summing E ≤ J therefore costs O((J+1)^2 3^(−a)).
This estimate also covers the empty remainder. The l loops cost
2^(−l). For a fixed number of earlier unrestricted gaps their
total weight is at most one since ∑_{e≥1} 2^(−e) = 1.

Including any residual initial ternary restriction gives at most
poly(J) 3^(−r) c^l after summing over t and l using their maximum
allowed l. For V this maximum is at most r. For W it is below s,
including when t < s. This proves both estimates. The signed
calculation is a finite variant of the first-return distinction in
[Freelan Lab, Proposition 4.3](https://rstation.ai/problems/collatz/papers/200/v1).

## Transfer to infinite basins

For each retained u let A_u be the odd labels ≤ B whose orbits
visit u, and D_u those that do so without ever visiting the associated
x. From odd starts above B, membership in either basin event is
decided at the first odd landing ≤ B, since both x and u are below B.
Consequently the upper natural densities of the two events are at
most μ_B(A_u) and μ_B(D_u). Indeed odd octave limits give odd
initial-interval limits by geometric subdivision. Splitting all
integers by their initial power of two gives the same limits for
odd targets, with the tail bounded by a geometric series.

Each label belongs to at most J+1 of the A_u. Except for O(B X^(−0.026))
labels its path reaches [1,L] by time J, so every retained visit
is by then. Such a visit has u ≡ −1 modulo 3^r. If the last s
valuations were all one, the unique inverse would give x, so a
visit counted in D_u meets the bypass condition. The preceding
finite count summed over j therefore bounds the two total label
counts divided by B by

    poly(J) (2^(−r) + X^(−0.026)),
    poly(J) (3^(−r) c^s + X^(−0.026)),

respectively. This includes the exceptional labels by the uniform
overlap bound. To apply the landing law, sum its inequality over
the superlevel sets of each label multiplicity, at most J+1 sets.
This pays the absolute error only J+1 times. Both displayed main
terms dominate X^(−0.026) since 3^(−r) c^s = h. Thus

    ∑ μ_B(A_u) ≤ exp(O(√ln X)) 2^(−r),
    ∑ μ_B(D_u) ≤ exp(O(√ln X)) h.

Dividing by the progression size and using 2^(−r)/h = c^k gives
the stated upper bounds by Markov's inequality, enlarging C to
make the exceptional fraction vanish. Here P(x) is contained in P(u).

For the lower bounds, z = (2/3)^(k−1)(x+1)−1 is an odd unit
reaching x in k−1 odd steps. The floor at z suffices. Also 16x+5
is an odd unit since x ≡ −1 modulo three, and U(16x+5) = U(x).
Its basin is disjoint from P(x) since meeting both siblings would
make their common image periodic and hence u periodic. The floor
at the sibling gives the lower bypass estimate.

## What this leaves open

The sparse exceptional set can contain an entire escaping tail.
In fact all late states on one escape have a fixed small ancestor,
precisely the case discarded above when the height grows. The
absolute densities exhibited here tend to zero. A gain law restricted
to basins above a fixed positive density is still conceivable.
A cycle also falls outside the retained family. The counting argument
does not exclude one.

The return observation and parity count survive other fixed odd
translations. The congruence x+1 and the reflected loop at 1 come
from the unit translation. With 3x+b the one-step climb translates
x+b instead, and the signed inverse numerator becomes 2^e v+b.
In particular the mirror and +5 controls do not reproduce the stated
climb on the same progression. The analytic inputs concern +1 only.
