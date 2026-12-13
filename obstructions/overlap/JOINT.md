# How much can two Collatz corrections share?

This continues [the grouped offset calculation](../sparse/SUBSPACE.md). The strongest
result here uses elementary arithmetic. On any nonrepeating orbit growing
subexponentially, **two adjacent blocks starting at a fixed odd seed have
subexponential gcd of their corrections**, uniformly over the split. Both
corrections must be nonzero. This rules out exponential savings from
counting the shared primes only once in this setting.

The Lean proofs are finite inequalities. The limiting deductions below
and the interpretation of the proposed height inequality are on paper.

## The unconditional estimate

Use the shortcut map. Fix odd x prime to 3, assume its orbit never repeats,
and write u = T^s(x), y = T^t(x), t = s+r. Write a and b for the odd
counts through times s and t. The positive corrections C and E satisfy

    2^s u = 3^a x + C
    2^r y = 3^(b-a) u + E.

For each positive integer D there is I depending only on x,D such that

    gcd(C,E) ≤ 3^(I+floor(t/D)) · 2 H^(3(D+1))

whenever H bounds x+1, u+1, y and the absolute constant cap+1 from
[Growth.lean](../../Collatz/Growth.lean). See
[Joint.all_cuts](Ratios.lean). The second block must include an
odd step. Otherwise E=0 and the gcd can equal C.

If log₂ T^n(x) = o(n), take H to be the maximum of these four quantities.
For every ε>0 all sufficiently late orbit values up to time t are bounded
by 2^(εt), and the finitely many earlier values cost a constant.
Thus log₂ H = o(t) uniformly. At fixed D the upper limit of log₂ gcd / t
is at most log₂(3)/D. Let D grow **after** taking that limit. The proof
requires no bound on how fast I grows with D.

### Why there is a small nonzero multiple of the gcd

Set L_i = 2^i T^i(x) / (3^(odd count through i) x). Each even step
preserves L, and an odd step at z multiplies it by 1+1/(3z).
Thus L_i ≥ 1+1/(3x) for i≥1. The earlier theorem `uniform` bounds L
above on a nonrepeating orbit, so it tends to a finite λ>1.

For fixed 0≤c<d, eventually L_s^d > L_t^c for **all** t, since
λ^d > λ^c. Lean uses a discrete version. Choose an index maximizing
floor(3x L_i^c). From that index on, L_t^c < L_s^c + 1/(3x) ≤ L_s^(c+1).
This works simultaneously for the finitely many d≤D+1.

Now g = gcd(C,E) divides P−Q where

    P = (2^s u)^d (3^b x)^c
    Q = (2^t y)^c (3^a x)^d.

Indeed both prefix identities hold modulo g with zero corrections.
Also P/Q = L_s^d/L_t^c, so Q<P≤(cap+1)^d Q for late s.
Since C is prime to 6, divide the difference by

    F = 2^min(ds,ct) 3^min(bc,ad)

and retain a positive multiple of g. When |ds−ct|≤L, either P/F
has no remaining power of 3 from the multiplier, or Q/F has none.
Use the ratio bound in the second case. [Joint.shared](Shared.lean)
gives

    g ≤ 2^L (u^d x^c + (cap+1)^d y^c x^d).

For L=floor(t/D), bin the residues i s mod t for 0≤i≤D+1 into
intervals of width L+1. A collision supplies d,c with |ds−ct|≤L
and 1≤d≤D+1. When r>L this forces c<d. Short final blocks use
g≤E≤3^r(u+1), and early cuts use g≤C≤3^s(x+1).

### Consequence with abc

Assume the abc bounds in [Grouping.radical](Grouping.lean)
for arbitrarily large q. On a subexponential nonrepeating orbit as
above, uniformly for all splits with C,E positive,

    log₂ rad(CE) = t + o(t).

Indeed apply the single-block bound with R equal to each radical.
At fixed q their log sum is at least

    t − t log₂(3)/(q+1) − O_q(1+log₂ x+log₂ u).

Subtract at most log₂ g for duplicated primes, then let q grow.
The upper bound follows from CE ≤ 2^t u y. The gcd result alone
already bounds the savings even without abc.

## What the plane inequality adds

[Plane.Vojta](Plane.lean) is an explicit hypothesis motivated
by [the proposed Vojta Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
This project has not verified the manuscript.

*Derivation checked against the statement (Claude, 2026-12-13).*
The manuscript's Theorem A (p. 2) holds for smooth proper X over a
number field, reduced D with geometric normal crossings, big A, degree
bound r and rational ε > 0. It gives a proper closed Z ⊇ D and C with
h_{K+D}(x) ≤ d(F) + N^(1)_S(D,x) + ε h_A(x) + C for x off Z. The steps
below match it with X = P²_Q, the four lines (no three concurrent, so
normal crossings), A = O(1), r = 1 and d(Q) = 0. Excluded places only
shrink N^(1). Lean's `Exceptional` is a weakening: the X exponent and
homogeneity are not enforced. A weaker exceptional alternative makes
the hypothesis weaker, so the paper implies the Lean statement.

**Audit fix (Claude, 2026-12-13).** The Lean predicate now requires
G>0 and R>0, and `union_bound` and `Ratios.dichotomy` take 0<R. The
earlier form allowed G=R=0, which kills the height alternative; with
X=1, Y=2^e−1, Z=2^(e')−2^e, e>N and e'>N+Ne every monomial 2^v c X^l
U^i W^j has a different 2-adic order, so no exceptional polynomial
vanishes. That version was refutable and every consequence vacuous. Over Q use the four
lines XYZ(X+Y+Z)=0 in the projective plane. No three meet, and
K+D has degree one. Use the hyperplane height, degree bound one,
the infinite place and ε=1/(q+1). For positive integers X,Y,Z let
W=X+Y+Z. The primitive height is at least log(W/(3G)) if the common
divisor divides G. If XYZW divides a power of R, truncated counting
costs at most log R up to a constant. Exponentiating gives
W^q ≤ B(GR)^(q+1) off a proper closed set.

Take a nonzero homogeneous polynomial vanishing on that set, change
coordinates to X,U=X+Y,W, combine terms and clear denominators.
Distinct monomials have distinct pairs of U,W exponents. Bound these
exponents and the 2-adic orders of the coefficients by N. Lean allows
any polynomial with those bounds, a weakening of the fixed exception.

Use X=3^b x, Y=3^(b-a) C, Z=2^s E. For odd u and y=2^e y' with y'
odd, the orders of X,U,W are 0,s,t+e. A vanishing polynomial needs
two terms tied at minimum order. For t>N their U exponents differ,
so |ds−c(t+e)|≤N with 1≤d≤N and 0≤c≤N.
[Joint.union_bound and cover](Joint.lean) give, for R=rad(CE),

    2^(t(q+1)) ≤ B (6 x² R)^(q+1) 3^t (x+1)

outside a list of at most (N+1)²(2N+1) odd cuts per endpoint.
This conclusion allows exponential growth and repetitions.
[Joint.dichotomy](Ratios.lean) gives the alternative gcd
bound at late interior exceptions on a nonrepeating orbit, with
L=N and y replaced by its odd part.

## The mirror test and the gap

[JointCycles.lean](JointCycles.lean) checks both repetitions.
At 1, two consecutive blocks of length 2n each have correction 4^n−3^n.
At mirror 5, two blocks of length 3n each have correction magnitude
5(9^n−8^n). In both cases P=Q for d=2,c=1. Equivalently U²=XW
with signed corrections in the mirror. The common divisor can be
exponential. At 1 even the displayed plane bound fails for large n
at q=7 if exceptions are removed, since R≤4^n and t=4n.

The sign gives L increasing for plus and decreasing for minus. The
divisor argument only needs a nonzero difference and can reverse its
sign. The cycle examples show why it cannot exclude a nontrivial plus
cycle. Also, exponential growth can make the H cost linear in t on a
logarithmic scale. Finally, no argument here forces large overlap on
an escaping orbit. The estimate closes a possible shortcut in the
two-block method and leaves the Collatz conjecture open.
