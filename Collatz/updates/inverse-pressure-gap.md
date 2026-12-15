# A uniform inverse weight bound and a gap in binary prefix probabilities

**Computer-assisted paper proof.** Does the inverse mass test in
[PR 215 §3](https://github.com/AnarchoSystems/Collatz/pull/215)
detect the difference between escape and the known cycle? It does,
even with zero extra ternary digits. A uniform lower bound on
weighted predecessor counts is the key. It gives an exponential
gap also separating the known cycle from *all* hypothetical
nontrivial cycles. Proving that every positive integer falls on
the high side of the gap remains open.

## A statistic of a finite binary word

Take the shortcut T, halving evens and sending odds to (3x+1)/2.
For an input parity word of length t with a ones, read it backwards
as inverse steps E(Y)=2Y and O(Y)=(2Y−1)/3. It prescribes one
legality class C modulo 3^a, by clearing denominators (reduction
recovers every earlier congruence). This includes the whole space
for a=0.

Sample an infinite reverse word with independent letters, probability
3/4 for O. Its successive classes determine a random ternary root
with law μ. Write

    L = μ(C) / (3^a / 4^t).

Thus 1/L is the conditional probability of exactly the prescribed
reverse prefix given the class. No digits of the integer beyond
its first t binary digits are used. For the word from a positive
integer x, write L_t(x) for L, y=T^t x and g=3^a/2^t. Then
C contains y, and L=3^a μ(C)/g² is Q(t,0) in the earlier notation.

With r=51/50 and s=(112/111)² < r we have

* If x reaches 1, L_t(x) ≥ c(x) r^a for all sufficiently large t.
* If x never reaches 1, L_t(x) ≤ 2 x² s^a at **every** t.
* On an escaping orbit L_t(x) is even bounded uniformly in t.

Every positive orbit has infinitely many odd steps. Consequently
a single prefix with L_t(x)>2 x² s^a exists **if and only if**
x reaches 1. Equivalently the lower limit of L_t(x)^(1/a) is
at least r for every x precisely if Collatz holds. This is a
separation result, not a speedup over iterating the map.

## Upper estimate by deterministic forward paths

For a≥1 stop reverse words at the a-th O. Put

    Z_a(y) = 3^a μ(y mod 3^a) = sum 9^a / 4^j,

over legal stopped words of lengths j. This follows by partitioning
according to the stopping word. At a positive integer y every such
word ends at a positive odd integer W, and the forward gain from
W is at most y/W. Distinct words give distinct W. Otherwise two
visits to y on the path from W would have the same odd count,
impossible for a positive all-even return. Thus

    Z_a(y) ≤ y² sum_{W odd positive} W^(−2) < 2 y².

The bound includes Z_0=1. Now y/g is x times the product of
1+1/(3u) over odd inputs u along the forward path. If 1 is
never reached, each such u is at least 37. For reproducibility,
the first hitting times of 1 from 1,3,...,35 under T are

    0,5,4,11,13,10,7,12,9,14,6,11,16,70,13,67,18,10.

This gives the second claim. On a distinct orbit the product
is bounded by summability of reciprocals from
[logarithmic digits](logarithmic-digits.md), giving the third.

## A weighted predecessor certificate

For **every ternary unit** y and every a≥0,

    Z_a(y) ≥ c (9/16)^a r^a,                                     (1)

with an absolute c>0. We adapt the minimum over three lifts in
[Cassian Mahler, A Sharp Valuation Threshold for Collatz Predecessor Counts](https://rstation.ai/problems/collatz/papers/342)
(December 2026 manuscript). Here we seek growth per odd letter
after dividing out the gain squared of the 1-cycle. This leads
to a different normalization from predecessor counts by height.

Group the inverse steps through the next O. With v−1 preceding
doublings the new root is (2^v y−1)/3 and the normalized weight
is 4^(2−v). Keep only v≤10 with unit output. In particular (1)
holds even with this restriction in the defining sum.

Here is the complete integer certificate in recurrence form.
Use N=3^13=1594323. All arrays vanish on multiples of three.
For unit residues i in [0,N) initialize A₀(i)=2^36. Simultaneously
for each row set

    S_n(i,k) = sum over v=1,...,10 with 2^v(i+kN) ≡ 1 mod 3 of
        4^(10−v) A_n( ((2^v(i+kN)−1)/3) mod N )

    A_{n+1}(i) = floor( min_{k=0,1,2} S_n(i,k) / 65536 ).

The division is by 4^8. The minimum uses a common lift for all
terms of a row. The verification is to iterate 77 times and count
unit rows with 50 A₇₇(i) < 51 A₇₆(i). The count is **zero** over
1,062,882 rows. Extremes on the unit rows are

| n | minimum | maximum |
|---|---:|---:|
| 76 | 1901570163 | 439572061406893693 |
| 77 | 1940674018 | 448460207370726180 |

Two integer evaluations used respectively repeated doubling
modulo 3N and the following indexing shortcut. For i≡1 mod 3
take even v and step the output index by N/3 modulo N with
each lift. For i≡2 take odd v and step by 2N/3. Both used
unsigned 128-bit sums with positive 64-bit row outputs checked
before storage. Ten terms each below 2^82 fit, as do the final
cross products. No floating comparison enters the certificate.

Lift f=A₇₆ periodically to ternary units. For the actual y, the
residue modulo 3N selects one of the three lifts. The sum of
normalized child weights times f(child) is therefore at least
A₇₇(y mod N) ≥ r f(y). Iteration proves (1) with
c=min(f)/max(f). The same proof gives a strict improvement over
the weight of repeating the cycle even for paths entering it
for the first time. At root 1 take v=4 to reach 5, then start
the certificate at 5. No ancestor of 5 is on the cycle, so
these paths first hit 1 at their final forward step. Their
normalized sum for a≥1 is at least c r^(a−1)/16.

If x reaches the cycle, eventually y is 1 or 2 and
g² is comparable with (9/16)^a up to x-dependent factors since
each lap has one odd step and length two. Dividing (1) by g²
proves the first claim.

## What remains

The lower bound alone gives L ≥ c r^a 4^(t−2a) at a unit y.
This loses exponentially when t is near a log₂ 3, precisely
where a long noncontracting path could lie. Improving the
estimate requires information about the *particular* residue
specified by the reverse prefix or another argument to rule
out those words. A uniform bound cannot make Z_a(y) grow
exponentially for all units since its Haar mean is one.

For the mirror the inverse certificate survives by negating
the ternary root. The positive cycle 5,7,10 has gain 9/8,
so dividing by the forward gain squared no longer gives the
known-cycle lower estimate. At the mirror fixed point 1, L stays bounded.
To see this, separate the initial reverse self-loops at 1.
After leaving, a stopped path cannot return. Its remaining
forward segment to 1 is distinct, so the product of 1−1/(3u)
on it is bounded below uniformly by the same reciprocal-sum
lemma for intercept −1. Its gain is therefore at most C/W.
For a fixed number k of initial loops the square-sum bound
is now O((9/4)^k), including the all-loop case. Summing to a
and dividing by (9/4)^a proves boundedness. The sign matters
both for the gain comparison and for the cycle being contracting.
