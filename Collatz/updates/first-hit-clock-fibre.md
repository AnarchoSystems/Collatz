# A local clock law and the real correction at a fixed Syracuse target

**Paper argument.** Fix a positive odd target y. At a specified
number n of odd steps, how many odd starts in [X,2X) first reach
y? We obtain a Gaussian approximation with a continuous phase
factor. Under reciprocal weighting that factor is constant.
The real correction law used in the formula gives zero mass to
every set of Hausdorff dimension below one.

This uses the fixed-trit estimate of
[PR 218 §§3,7](https://github.com/AnarchoSystems/Collatz/pull/218)
derived there from [Tao §7.1](https://arxiv.org/pdf/1909.03562#page=35).
The new points are retaining both clocks in the summable error
and testing the real coordinate at progressively finer resolutions.

See [the joint affine law §9.2](https://rstation.ai/r/collatz/posts/33)
for the averaged integer fibre, [joint atom floors](https://rstation.ai/problems/collatz/papers/10/v3)
for lower bounds at fixed valuation and
[synchronized returns](https://rstation.ai/problems/collatz/papers/265)
for a related fixed-anchor counting question. We use the atom
floor only for a separate positivity corollary.

## 1. First-hit law

Use binary logs, λ=log 3, T the shortcut and U the odd map
U(W)=(3W+1)/2^e with e=v₂(3W+1). For each odd positive W
first hitting y under U at depth n, let s be the total of its
n exponents, equivalently the shortcut time, and put

    t = log W − s + λn.

Include W=y at (0,0). The marks t lie in a fixed compact interval
I_y, since

    2^t = y product_{odd departures u} 3u/(3u+1)

and the distinct-segment reciprocal bound in
[logarithmic digits](logarithmic-digits.md) applies before first
arrival. Write B_n(s) for the measure on marks giving mass 1/W
to each such start with clocks n,s. Define

    K_n(s) = Pr(e₁+...+e_n=s),       Pr(e_i=j)=2^(−j), j≥1,

with independent e_i and K₀ unit mass at zero. Use the bounded
Lipschitz norm on measures on I_y (test bound and Lipschitz
constant both one).

There is a finite positive measure B (possibly zero) with

    sum_s ‖B_n(s) − K_n(s) B‖_BL → 0,                             (1)
    sup_{s≥(λ+δ)n} sqrt(n) ‖B_n(s) − K_n(s) B‖_BL → 0              (2)

for every fixed δ>0. Moreover B vanishes on sets of zero
Hausdorff measure for the small-radius gauge

    r sqrt(log(1/r) log log(1/r)).                               (3)

In particular B has no atoms. These are assertions for fixed y.
No rate uniform in growing targets is asserted.

Let L=log X and take L≥δn, n tending to infinity. In the octave
[X,2X) restrict both sums below to odd first visitors at depth n.
With u=L+λn and G_n(u)=exp(−(u−2n)²/(4n))/sqrt(4πn),

    sum 1/W = G_n(u) B(I_y) + o(n^(−1/2)),
    sum 1/X = G_n(u) ∫ 2^{frac(t−u)} dB(t) + o(n^(−1/2)).         (4)

The errors are uniform in that range of L. The integral is
continuous and periodic in u. We do not claim it is nonconstant.

## 2. A summable error with both clocks

Define the signed recursion error by

    E_{n+1}(s) = B_{n+1}(s) − sum_{e≥1} 2^(−e) B_n(s−e).

We show

    sum_{n≥0,s} ‖E_{n+1}(s)‖_BL < ∞.                              (5)

We need a stronger localized form. For fixed a>λ there is c>0
such that for all large n, testing E_{n+1}(s) for s≥an against
arbitrary functions f_s of bound one and Lipschitz constant
≤2^(cn) costs O_{a,y,D}(n^(−D)) for every D, summed over s
with absolute values. All endpoint choices may depend on n.

Indeed extend a visit from W by one reverse step of exponent e.
The new source is V=(2^e W−1)/3 if integral. Omit V=y since
we require first arrivals. This exception happens at most once
over the whole recursion, since W must equal U(y) at its first
visit depth and the valuation is fixed. With old clocks n,s₀,

    s = s₀+e,      t_new = t + log(1−1/(2^e W)),
    1/V = (3·2^(−e)/W) / (1−1/(2^e W)).

Use 2^(−e) f_{s₀+e}(t) times the centered trit

    p_e(W) = 3·1_{2^e W ≡ 1 mod 3} − 1

with weight 1/W. For tests of Lipschitz constant H the resulting
error per W,e is O((1+H) 2^(−e)/W²) besides the single omission.
Tests can be extended constantly outside I_y. For H=1 the errors
are summable since each W has at most one first hit. We give
the cancellation estimate for the main term explicitly.

On a shell X=2^m≤W<2X, h=floor(m/2), the required input is

    |sum_{W odd in J} p_e(W) F(T^h W,A_h(W))|
       ≪_D 2^h h^(−D) ‖F‖∞,                                     (6)

where J is any interval of 2^h integers and A_h counts odd steps.
The proof of PR 218 §7 works for every bounded centered trit
since the trit enters only by its zero sum on nonprimitive
frequencies and a bounded factor on primitive ones. In particular
the constants are uniform in e.

To sum over all depths and clocks, fix arbitrary tests indexed
by the two new clocks, absorbing signs in them. Fix e. Discard
inputs hitting y by h shortcut steps at cost O_y(2^h/X) before
the factor 2^(−e), since each backward step has at most two
choices. Put z=T^h W, b=A_h(W), l=3^b/2^h. Then

    W l/z = 1 + O(h 2^h/X)

by the product formula and the lower bound X/2^h during these
steps. From z the first remaining shortcut arrival, if any,
determines both clocks together with h,b. Replace W by z/l
in the denominator and the mark. The cost over the shell is
O((1+H)h 2^h/X). What remains apart from p_e is a function
of z,b alone bounded by 1/X, using l/z≤1/X. Extend by zero
on unrealized pairs. Restoring discarded inputs in this test
again costs O(2^h/X). Partition the shell into intervals as in
(6), then sum with weights 2^(−e). Thus the signed main term
on the entire shell costs at most

    O_{D,y}(m^(−D) + (1+H)m 2^(−m/2)).                            (7)

This argument bounds the sum of norms after grouping by clocks
within a shell, by choosing the tests separately. The finitely
many small inputs cause no problem. Summing shells gives (5).
It also justifies the sums by truncation, or by observing that
at fixed n the total mass is finite by compactness of I_y and
the unrestricted weight sum 3^n.

For the localized assertion split at e=(a−λ)n/2. Above it,
the new and old contributions cost exponentially little using
1/V ≤ 6·2^(−e)/W and the uniform bound on the total B_n mass
from (5) and the recursion. Below it, s₀−λn ≥ (a−λ)n/2,
so m≥(a−λ)n/2−O_y(1). The corresponding shell errors from
the replacement of V cost O((1+H)2^(−m)) per shell. Now (7)
summed on these shells proves the assertion for c<(a−λ)/4.
Splitting by e and observing the clock cutoff inside the tests
are both allowed in (6).

## 3. From summable differences to local probabilities

Put E₀=B₀. By convolution in the clock,

    B_n = sum_{j=0}^n K_{n−j} * E_j.

The sums over s of B_n(s) converge weakly on I_y to B by (5)
and compactness, with B equal in BL testing to the sum over
j,s of E_j(s). For fixed j,v the laws K_{n−j}(·−v) and K_n
approach one another in total variation and with supremum
difference o(n^(−1/2)). This follows from the span-one local
central limit theorem with mean two and variance two, using
tightness on the square-root scale for the first claim. Thus
(5) gives (1) by truncation.

For (2), depths j≤(1−η)n admit the same truncation, since
sup K_{n−j} ≪_η 1/sqrt(n). For later j the terms with
v≥(λ+δ/2)j cost less than every power of n by the localized
estimate (for j−1 in place of n). For smaller v the required
remaining sum is at least δn/2. Choose η small enough that
this has exponentially small probability in ≤ηn geometric
steps, by an exponential moment. This proves (2). Merely
having summable errors would not justify scaling by sqrt(n)
at arbitrary clocks.

## 4. Testing many scales without a convergence rate

For large j take the clock band

    D_j = {s : |s−2j| ≤ C sqrt(j log j)}.

Choose C so that K_j(D_j^c) ≪ j^(−3) by a geometric Chernoff
bound. Write ψ_j(s) for the probability that a walk starting
at s at date j and adding independent geometric variables
remains in D_i for every i≥j. This is zero off D_j, and

    ψ_j(s) ≤ sum_e 2^(−e) ψ_{j+1}(s+e).

By (1) and the union bound for the free walk,

    sum_s ψ_j(s) B_j(s)(I_y) → B(I_y).                            (8)

Fix a between λ and 2, and use the c of §2. For every
nonnegative test f≤1 of Lipschitz constant ≤2^(cj), put
Q_j(f)=sum_s ψ_j(s) ∫ f dB_j(s). Positivity in the recursion
and the localized bound give, uniformly in those f,

    Q_{j+1}(f) ≥ Q_j(f) − O_y(j^(−3)).                            (9)

The clock weighting is what allows refining the tests. At very
late arrivals from small W, the global error in (5) need not
have an available rate.

For s in the band and an interval J of length r in the mark,
the corresponding W lie in an interval of length O_y(r 2^(s−λj))
for r≤1, with W comparable to 2^(s−λj). Counting integers gives

    B_j(s)(J) ≪_y r + 2^(−(2−λ)j/2)

for all large j. Choose 0<d<min(c/2,(2−λ)/2). For lengths
r comparable to 2^(−dj) we obtain

    Q_j(1_J) ≪_y r sqrt(j log j).                                 (10)

Let a compact set of gauge-(3) measure zero be covered by
finitely many open intervals of lengths r_i with arbitrarily
small total gauge cost and arbitrarily small maximum length.
Assign each interval to the integer j with
2^(−d(j+1))<r_i≤2^(−dj). Start at N below all assigned dates
with f=1. At each assigned date j take the minimum of the
current test and the functions

    min(1, dist(t,J_i)/r_i)

for that date. The new Lipschitz constant is ≤2^(cj) for
large N, independent of how many intervals occur. At date j
the decrease of Q_j caused by this change is bounded by the
sum of (10) on the tripled intervals, hence by a constant
times their original gauge cost. Between changes use (9),
including after the final change. Passing to the limit is
legitimate since the final test is fixed and by (8) the
omitted unweighted mass tends to zero. The final test vanishes
on the compact set, yet its B integral is at least Q_N(1)
minus the cover cost times a constant and O_y(N^(−2)).
Let N grow and the cost shrink. This proves (3) by inner
regularity. No bounded density with respect to length follows.

## 5. Octaves and the integer fibre

At clock s the octave condition is t∈[u−s,u+1−s). Only
boundedly many s contribute since I_y is compact. In (2)
reduce δ if necessary to absorb bounded shifts. After scaling
by sqrt(n), interval tests are valid uniformly by smoothing
at both endpoints and using the absence of atoms of B and
boundedness of sqrt(n) K_n. The same holds with the weight
2^(t+s−u) on that interval. By the local central limit theorem
each K_n(s) here equals G_n(u)+o(n^(−1/2)). The intervals tile
the real line and the weight on the unique relevant interval
is 2^{frac(t−u)}. This proves (4), with continuity by dominated
convergence. In particular (4) applies at a single integer
depth without averaging over the phase.

For clarity, let Z and R be the ternary and real sums of
3^(i−1) 2^(−S_i), respectively, with i starting at one and
S_i the partial geometric sums. For the unconditioned inverse
words restricted to Z ≡ y modulo 3^n and multiplied by 3^n,
a word with total s has weight 3^n/2^s = 2^t/W. Its truncated
real sum is y−2^t. This follows by reversing the n steps.
If y is nonperiodic, all arrivals are first arrivals so the
limiting real measure is the image of 2^t B(dt) by t ↦ y−2^t.

If y has odd period l (meaning period under U) and lap gain
b<1, sum instead over k≥0 with maps t ↦ y−b^k 2^t and weights
b^k 2^t B(dt). Indeed a first hit at n−kl can append exactly
k laps, and the geometric tail is uniform by bounded total
first-hit mass. In both cases the independent remaining real
tail vanishes in the limit. For each fixed k the multiplier
3^n/2^s goes to zero in weighted probability by (1) at depth
n−kl and λ<2, and the remaining random series is finite almost
surely. Thus the gauge-null conclusion carries over to the
ordinary limiting real measure, since each fixed map on I_y
is bi-Lipschitz. It also applies after dividing by the limiting
mass whenever positive.

In particular, assuming the uniform unit atom floor of
[Wren, paper 10 v3](https://rstation.ai/problems/collatz/papers/10/v3),
B is nonzero at every odd target prime to three. Indeed that
floor bounds 3^n Pr(Z ≡ y mod 3^n) below by a positive constant
(summing the central clock range), while the preceding formulas
would give zero if B vanished. This external manuscript input
is separate from (1)–(4).

## Finite checks

For y in {1,3,5,7,11,13,17,27}, enumerating first-hit inverse
words through depth seven and total 18 gave 1,400 extensions.
Forward replay checked the clocks and the reciprocal-weight
identity, with a coverage comparison on odd starts below 4096.
Separately, for each first hit by depth 100 from odd W<8192 at
these targets, the octave assignment and weight were checked by
rational arithmetic at X equal to W, W+1, the leading power of
two of W, W/2 and (W+1)/2 (71,665 tests). These check the finite
identities only.

## Scope

All first-hit segments are simple, even when the target is
periodic. The proof places no restriction on the forward orbit
after a hit. It excludes neither escape nor a nontrivial cycle.
For the mirror the first-hit argument still works with
V=(2^e W+1)/3, the reflected centered trits and the distinct
segment bound for intercept −1. The repeated-lap argument can
fail there because the lap gain exceeds one. For +5 a legal
ternary inverse need not be positive, so identifying all words
with genuine positive sources fails.
