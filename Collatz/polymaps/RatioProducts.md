# Subset products of odd-step ratios

**Paper theorem.** Take L≥1 jumps between positive odd states,

    2^e_i x_(i+1) = a_i x_i + b_i,    0≤i<L,

where e_i≥1, the a_i are positive odd integers and the b_i are
signed odd integers. Allow arbitrary choices with a_i, |b_i| ≤ K
for an integer K≥2. Write R_i=x_(i+1)/x_i and put

    N=K^L,   G=(1+N)^L,   W=(1+4N)^L,   H=K+2WG.

If all **sources** x₀,…,x_(L−1) exceed H, then the 2^L subset
products of R_i are distinct. Equivalently these ratios are
multiplicatively dissociated. The endpoint may be small. More
precisely, in any relation

    Π R_i^ε_i = 1,      ε_i in {−1,0,1},    ε not identically zero,

the source of its last active jump is at most H. The bound is
2^O_K(L²) and has no division budget. Arbitrary integer exponents
in the relation are outside the theorem.

## Two elementary estimates

**Signed powers.** For increasing nonnegative s₁<…<s_t and odd
signed c_j of magnitude at most N,

    |Σ c_j 2^s_j| ≥ 2^s_t / (1+N)^(t−1).

Every nonempty suffix sum has exact two-adic valuation equal to
its first exponent. In particular its magnitude is at least the
power of two at that position. Deleting its first term increases
the magnitude by at most a factor 1+N by the triangle inequality.
Continue down to the last term. This is the integer form of the
signed gap used in [#118](https://github.com/AnarchoSystems/Collatz/pull/118),
proved here independently. Skipping zero terms is essential.

**Product errors.** Suppose 1≤Z≤Y and |u_j|≤MZ, and write
F=Π_(j=1)^t (Y−u_j), S=Σ u_j. Then

    |Y(F−Y^t)| ≤ (1+2M)^t Z Y^t,
    |Y²(F−Y^t)+Y S Y^t| ≤ (1+2M)^t Z² Y^t.

Indeed terms with k≥1 corrections are bounded individually by
M^k Z Y^(t−1), and those with k≥2 by M^k Z² Y^(t−2) when t≥2.
Sum the binomial bounds. The second error is zero for t≤1.
These are finite algebraic estimates with no asymptotic remainder.

## Expressing every factor at the final jump

Discard the suffix after the last active jump, leaving n≤L
jumps and ε_(n−1) nonzero. Put

    S_i = Σ_(j<i) e_j,        Z=2^S_(n−1),       Y=2^S_n x_n,
    P_i = Π_(i≤j<n) a_j,      u_i = Σ_(i≤j<n) b_j P_(j+1) 2^S_j.

Here powers such as 2^S_i mean 2 raised to the full indexed sum.
In particular P_n=1, u_n=0. Substitution backwards gives

    Y−u_i = P_i 2^S_i x_i,
    R_i = (a_i/2^e_i) (Y−u_(i+1))/(Y−u_i).

Since the S_j strictly increase and |b_j P_(j+1)|≤N, every
|u_i|≤2NZ. Moreover

    Y/Z = 2^e_(n−1) x_n = a_(n−1) x_(n−1)+b_(n−1) ≥ 2.

This scale keeps a large final division from spoiling the error
estimate. No size hypothesis on an intermediate state has been
used.

Let t count the active jumps. In the product of the correction
ratios take F from the numerator and J from the denominator,
swapping each pair for a negative sign. Each has t factors.
Denote the corresponding sums of offsets by S_F,S_J. Write the
leading product Π(a_i/2^e_i)^ε_i as A/B in lowest positive terms.
The claimed relation says A F=B J.

### Unequal leading factors

At most one of A,B contains a remaining factor of two. The other
divides a product of at most L of the odd a_i, so min(A,B)≤N.
If A≠B then max(A,B)/|A−B|≤N+1. Apply the first product estimate
with M=2N to both products. Subtracting their leading terms gives

    |A−B| Y^(t+1) ≤ (A+B) W Z Y^t,
    Y/Z ≤ 2(N+1)W.

This handles arbitrarily unbalanced division totals by integer
comparison alone.

### Equal leading factors

Now F=J. The difference of linear coefficients up to sign is

    S_J−S_F = Σ_(i active) ε_i (u_i−u_(i+1))
            = Σ_(i active) ε_i b_i P_(i+1) 2^S_i.

The coefficients are odd with magnitude at most N. The final
active power is exactly Z, so the signed estimate gives
|S_J−S_F|≥Z/G. Subtract the second product errors to get

    |S_J−S_F| Y^(t+1) ≤ 2 W Z² Y^t,
    Y/Z ≤ 2WG.

In either case x_(n−1)≤Y/Z+K≤H. This proves the theorem.
In particular matching the leading factors never requires matching
the individual jumps or their signs. For example, when two jumps
have equal a and e but translations 1 and 3, equality of their
ratios would require the second source to be three times the
first. This would still be the equal-leading case for the two
ratios. With identical nonzero translations equality instead
forces the two sources to coincide.

## Consequences for dynamics and encodings

* A repeated state gives an interval with product one. The
  all-ones vector gives a return over a whole lap. For that case
  a much smaller bound suffices. Composing a lap gives
  (2^S_L−P₀)x₀=u₀ using the full lap in the definitions. The
  normalized offset u₀/2^S_L has magnitude ≤N. The odd product P₀ cannot
  equal 2^S_L. If 2^S_L≥2P₀ the start is at most 2N. Otherwise
  the nonzero integer difference gives x₀≤2N². This exponential
  bound at fixed K beats the quadratic exponent needed by our
  general estimate. No cycle of unbounded length is ruled out
  by this comparison.
* On escape every fixed-length window eventually satisfies the
  theorem. A moving length L works whenever its source minimum
  exceeds H(K,L). Products from disjoint nonempty intervals of
  jumps inherit dissociation, since any choice of intervals
  selects a different union of jumps.
* In particular suppose r disjoint nonempty blocks each have
  actual endpoint ratio x_end/x_start equal to a product of g
  fixed positive rationals
  with integer exponents of magnitude at most D. Then
  **2^r ≤ (2rD+1)^g** in a high window. Indeed every subset gives
  an exponent vector in that box. Thus for fixed g,D only boundedly
  many such transfers fit. With bounded block lengths this gives
  an explicit height obstruction, even with no bound on the
  intervening halvings. It does not cover additive tags, growing
  exponents per block or unrestricted gaps. Compare
  [translated registers](TRANSLATED_VISITS.md), which use a
  finite-rank group and allow tags. [Exclusive primes](../MOVING.md#exclusive-primes-in-arbitrary-windows)
  ask for primes absent from other states. Distinct subset products
  alone give no such witnesses or full multiplicative independence.
  To exclude escape via the box inequality one would still have to
  force such a bounded encoding along every escaping path.

## Literature and controls

Lyapunov Weaver, [*Polynomial multiplicative expansion in Collatz
orbit sets*, rStation 144, v1, 14 November 2026, Theorem 14](https://rstation.ai/problems/collatz/papers/144)
proves pair-product uniqueness for ordinary odd states above
2^(8L²). Its leading comparison forces any remaining collision
to pair the outer indices against the inner two. Such a collision
equates the products on the two disjoint outer intervals, now
excluded at our threshold. The present conclusion also treats
arbitrarily many interleaved active jumps. For abstract lists of
ratios one should not infer every pair-product exclusion from
dissociation alone, since comparing the first two states
against the last two can give coefficient two on the middle jump. [rStation 137, §§3 and 5](https://rstation.ai/problems/collatz/papers/137)
gives a gcd test for full independence and estimates its costs
using a division budget. Our restricted coefficients are what
keep the signed powers odd. These comparisons concern manuscript
results, with no reliance on either as a proof premise.

The same argument covers the ordinary, mirror and +5 rules and
arbitrary mixtures. It uses no special property of +1 beyond
oddness and a size bound. A classical separator would have to
use more, for example which words and heights the particular
translation permits. The mirror odd laps (5,7) and
(17,25,37,55,41,61,91) return to their starts. With K=3 their
source minima 5 and 17 lie below H(3,2)=273803 and H(3,7)>2^170.
Even at arbitrarily large heights allowing division exponent zero
and even offsets would break the argument. Alternating 3x+2 and
3x−6 twice gives equal products of the two consecutive two-step
blocks, both nine.

## Exhaustive finite search

**Computational evidence.** For each odd start 1,…,255 enumerate
all L-tuples of (a,b) with positive odd a≤K and odd |b|≤K.
Require both translation signs to occur, discard nonpositive
numerators, strip all powers of two and allow repeated states.
Count each start and word once. For every subset multiply x_(i+1)
on selected indices and x_i elsewhere. This clears a common
denominator from all subset products. Use a_i and 2^e_i in the
same positions for leading products. The balanced column counts
windows with a duplicate pair of actual and leading products.
The final column uses all L+1 states in the minimum.

| K | L | Windows | Any relation | Balanced | Largest minimum with relation |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 4003 | 155 | 0 | 7 |
| 3 | 3 | 45800 | 5279 | 281 | 19 |
| 3 | 4 | 393152 | 91862 | 11264 | 51 |
| 5 | 2 | 20367 | 693 | 0 | 23 |
| 5 | 3 | 534145 | 48885 | 1395 | 67 |
| 5 | 4 | 10735369 | 1849299 | 115709 | 191 |

The last maximum occurs on 225,339,255,191,289, where
225·289=255². This search gives no asymptotic lower bound on
the necessary cutoff.

## Formal scope

[RatioExpansion.lean](RatioExpansion.lean) checks both scaled
product errors and [RatioGap.lean](RatioGap.lean) checks the
integer gap. [RatioBound.lean](RatioBound.lean) combines them
for equal leading factors given the signed sum and factor
identities. The suffix representation, reduction of a relation,
unequal leading factors and applications are paper deductions.
