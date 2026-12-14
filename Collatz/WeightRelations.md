# Small integer combinations of nearby block weights

**Paper theorem.** Fix odd integers a≥3 and b, and positive integers r,B.
Halve even integers and send odd x to (ax+b)/2. There are computable
positive integers K,H,n₀ and a computable rational δ>0 with the
following property. Start at any signed integer |x|≤2^(Bn), n≥n₀.
Read the first K aligned blocks of n parities before steps. Suppose
they use l≤r different words, with weights k₁,…,k_l (numbers of ones)
of spread at most δn. Write X_j for the state after jn steps.

If X₀,…,X_K are distinct, then some integer vector m satisfies

    Σ m_i = 0,    Σ |m_i| ≤ H,    1 ≤ |Σ m_i k_i| ≤ H.       (1)

Zero combinations are harmless. For instance, for any number of words
of weights in {k,k+d} with H<d≤δn, a collision is forced. The same
holds for weights in any one residue class modulo d under the spread
bound. No frequency or ordering condition is imposed. A pair of
weights differing by one already satisfies (1) when H≥2.

The comparison below specializes the approach of
[#92](https://github.com/AnarchoSystems/Collatz/pull/92).
We include its proof for unit absolute values. This is a paper
argument without new Lean verification.

## What the comparison needs

Let E be a countable field with real valuation ν, containing nonzero
h_i and elements z,d_i,X. Suppose F=Q(h₁,…,h_l) is trivially valued,
ν(z)=1, and d_i,X have nonnegative valuation. Require for all polynomials
P over F in z,d_i,X with nonzero evaluation

    ν(P) ≤ D deg P.                                          (2)

For a finite word p on the labels write

    S_p = Σ_(j<|p|) d_(p_j) z^j ∏_(t<j) h_(p_t).

Suppose a one-sided word u satisfies

    ν(X−S_p) ≥ |p|      for every prefix p,
    ν(S_p−S_q) ≤ 1      for any two length-two factors p,q
                         of u beginning in different letters.     (3)

**Comparison.** If F embeds in ℂ with every |h_i|=1, u is ultimately
periodic. In particular no recurrence assumption is needed.

### Descent by a dimension count

Work in the completion of E. Summation embeds M=F((z)), since
the first term of every nonzero Laurent series determines its
valuation. For a one-sided word w set

    H_j(w) = ∏_(t<j) h_(w_t),     f_i(w) = Σ_(j≥0, w_j=i) H_j(w) z^j.

By (3), X=Σ d_i f_i(u). Restrict E to F(z,d₁,…,d_l,X).
Choose a transcendence basis y₁,…,y_b′ of size b′ over F(z) among the d_i,X.

These y remain algebraically independent over M. Otherwise take a
nonzero polynomial relation over M. Give y positive integral weights
separating the finitely many monomials of this relation, for instance
powers of a base exceeding all exponents. Solve for the heaviest
monomial and reduce its multiples repeatedly. If W is the largest
variable weight, a monomial of ordinary degree ≤m needs at most Wm
reductions along each path, since each step decreases weight.
If −A≤0 bounds the replacement coefficients' valuations from below,
all resulting Laurent coefficients have valuation ≥−AWm, also
after multiplication by nonnegative powers of z. There are only
O(m^(b′−1)) possible surviving monomials in y. Each has weight
at most Wm and some exponent smaller than the corresponding
exponent of the heaviest monomial. The case b′=0 is immediate.

Fix reductions of all monomials in z,y of total degree ≤m and
extend linearly over F. Keep the coefficients of Laurent degrees
−AWm through floor(Dm) for each surviving monomial, taking A integral.
This records O(m^b′) scalars for a domain of dimension of order
m^(b′+1). A nonzero kernel polynomial evaluates to a nonzero element
by independence over F(z) and transcendence of z. Its valuation
exceeds Dm since the y have nonnegative valuation. This contradicts (2).

Now K=M(y) has a finite separable extension KE inside the completion.
Take a K-basis from monomials in the generators of E. The coordinates
of X,d_i are in K and algebraic over F(z,y). Indeed apply all
K-embeddings into an algebraic closure to their basis expansions.
The matrix of conjugate basis elements is invertible by separability,
and its entries and the conjugate right sides are algebraic over
F(z,y). Solving gives the assertion.

Extend the prescribed embedding of F to K by mapping z to the
formal variable Z and y to complex constants algebraically independent
over the image of F. Such constants exist by countability. Comparing
Laurent coefficients shows these constants are independent over
the coefficientwise image of M, so the map is injective.
Consequently in each coordinate we have an identity

    R(Z) = Σ_i c_i(Z) f_i(u;Z)                                (4)

with algebraic Laurent series over ℂ(Z), writing f_i(w;Z) for the
embedded series. A zero in every coordinate for a difference of
futures pulls back to a zero of the original d_i-weighted difference.

### Comparing the futures

This is a version of the right-limit argument of
[Breuer and Simon](https://web.ma.utexas.edu/mp_arc/c/10/10-29.pdf).
Multiply (4) by a power of Z to remove poles at zero. Algebraic
power series converge near zero by the convergent Puiseux theorem.
Continue their germs together along a path in the disk to a small
open arc of the unit circle avoiding the finitely many singular
values. Equation (4) persists on the inside since the f_i have
bounded coefficients.

A right limit s is a two-sided word obtained by centering u at indices
m tending to infinity with each finite window stabilizing. Define
B₀=1 and B_(j+1)=B_j h_(s_j) for all integers j, using the complex
images. All these coefficients have modulus one. Divide (4) by
Z^m H_m(u), take radial limits against any smooth angular test φ
supported inside the arc, then pass along those centers. This gives

    Σ_(j∈ℤ) B_j ∫ φ(t)c_(s_j)(t)t^j dμ(t) = 0

with normalized angular measure μ. Indeed the relative coefficient
H_(m+j)(u)/H_m(u) converges to B_j. Two integrations by parts
give a summable bound O((1+|j|)^−2) for the localized integrals.
For the radial limit at fixed m the analytic factors have uniformly
bounded derivatives near the support and only m negative modes
occur. After taking that limit the bound is independent of m.
The R term tends to zero by the same Fourier estimate.

Subtract for two limits s,s′ with identical pasts. All negative
modes cancel. Put D_i(Z)=f_i(s⁺;Z)−f_i(s′⁺;Z), using the futures
from index zero. For coefficients e_(i,j) of D_i define on smooth
circle functions

    L_i(ψ) = Σ_(j≥0) e_(i,j) ∫ ψ(t)t^j dμ(t).

Then Σ L_i(φ c_i)=0. Choose a smooth cutoff χ supported on the
arc and equal to one near an interior point. For ζ near that point

    Σ_i L_i((c_i(ζ)−χ(t)c_i(t)) t/(t−ζ))

is holomorphic across the circle. Near the point use the analytic
divided difference, elsewhere the denominator stays separated from
zero. Uniform bounds on two angular derivatives on compact subsets
justify locally uniform summation. Off the circle the cutoff terms
sum to zero by the test identity. Geometric expansion gives
L_i(t/(t−ζ)) equal to zero outside and D_i(ζ) inside. The identity
theorem and continuation back to zero now give Σ c_i D_i=0
as germs in every coordinate.

Pulling back gives Σ d_i(f_i(s⁺)−f_i(s′⁺))=0. Distinct initial
letters would contradict (3), since the first two labels of each
future occur in u and the omitted tails have valuation at least two.

If u is not ultimately periodic, every length has a factor with two
different right extensions. Otherwise the length windows evolve by
a function on a finite set. Center two occurrences at the following
letters. The centers go to infinity with the lengths, so simultaneous
subsequence extraction gives precisely the forbidden right limits.
This proves the comparison even if some letters occur only finitely often.

## Finite tests

Choose an integer c with 2^c≥a+|b|+4 and D=(r+1)c+B+1.
At stage s≥1 try all l≤r and all length-s words on l labels.
Discard a word with identical runs of length B+cj+3 starting at
i<j, both runs fully observed (positions start at zero). Indeed
equality of t blocks forces 2^(nt) to divide X_i−X_j by oddness of
the branch slopes. The step bound |T(y)|+1≤2^c(|y|+1) gives
|X_i−X_j|≤2^((B+cj)n+2). Thus these runs force equality.

Enumerate rational polynomials in h_i,z,d_i,X and all their sum and
product equations. Take increasing finite lists exhausting both,
including the variables, 0,1 and all expressions in (3) observed at
this stage. Include the operands and results of each listed equation.
Use the union across words, retaining earlier lists. For a nonzero
formal polynomial P allow ∞ or a real value in

    [−1/s, D deg_(z,d,X) P + 1/s].

Require v(0)=∞, v(1)=0, v(z)=1, v(h_i)=0, multiplicativity,
the ultrametric inequality for listed sums, and (3) on the candidate.
These are finite rational linear tests with Boolean choices.

One additional test concerns just the listed polynomials in h alone.
For their combined monomial support choose an equality pattern of

    α ↦ α·w,    w∈ℤ^l,    w₁=0.

Only realizable patterns are used. Solve the homogeneous equality
equations over Q and reject if any required difference vanishes on
the entire solution space. Otherwise finitely many proper hyperplanes
cannot cover that space, and denominators can be cleared.
Require v(P)=∞ exactly when the coefficients of P sum to zero
separately in every class. Otherwise require a finite value, which lies in [−1/s,1/s].

## Why some stage rejects all candidates

Otherwise pass to stages tending to infinity with fixed l. Stabilize
prefixes, equality patterns and infinity flags diagonally, and take
limits of every bounded finite coordinate. The limit word u cannot
be ultimately periodic, since two identical tails would violate a
fixed finite run test. The polynomials valued ∞ form a proper prime
ideal by the operation rules. On the quotient, representatives of
the same class have equal valuation by the ultrametric inequality
in both directions. Take its fraction field E. Rational nonzero
constants remain units by the equations with their inverses. The
bounds imply trivial valuation on F and give (2) by clearing
coefficients from F. All conditions (3) pass to the limit.

For each stage choose a realizing w. In ℤ^l take the subgroup N
of vectors v with v·w eventually zero along this subsequence.
Every such zero test stabilizes since v is a difference of two
nonnegative exponent vectors and their monomials eventually appear.
N is saturated since integer multiplication by a nonzero scalar
preserves the zero test. Thus Γ=ℤ^l/N is finitely generated free
abelian. The additional test says precisely that the kernel of
evaluation on Q[h_i] is the kernel of sending each h_i to the
basis symbol of the class of the ith coordinate vector in Q[Γ].
Indeed every fixed polynomial is eventually tested and its classes
are exactly the stabilized classes.

Choose a basis of Γ and send its elements to algebraically independent
points on the complex unit circle. This is possible successively
because algebraic closure of a countable field is countable. The
Laurent polynomial ring Q[Γ] embeds, including in rank zero. Hence the
induced embedding of the evaluated polynomial ring extends to F with
all |h_i|=1. The comparison contradicts the run test. This proves
termination without computing the embedding.

## Why the rejecting stage gives constants

Take K equal to the first rejecting stage. For each nonzero polynomial
P listed at K choose Q>0 integral clearing its coefficients and let R
be the sum of absolute coefficients of QP. Write e for the sum of the
individual h_i degrees and m for the total degree in z,d_i,X.
Choose H≥2 so that for all listed h-only polynomials a^H>R and for
any two h-monomials in the combined h-only support

    2 Σ_i |α_i−β_i| ≤ H.

Choose 0<δ≤1 rational and n₀≥1 so that for every listed polynomial

    ceδ ≤ 1/(2K),     max{log₂ Q, log₂ R}/n₀ ≤ 1/(2K).

These choices use only finite lists across l≤r. Integer bit lengths
suffice for upper bounds on logarithms.

Suppose (1) fails and the boundary states are distinct. At an actual
level n≥n₀ set w_i=k₁−k_i, h_i=a^w_i, z=2^n/a^k₁ and X=x.
For word i write 2^n X_(j+1)=a^k_i X_j+C_i whenever it occurs, and
put d_i=−C_i/a^k_i. Then X_j=d_i+zh_i X_(j+1). The correction
updates by staying fixed or becoming aC+b·2^t at step t, so
|C_i|≤2^(cn). Unrolling gives the prefix inequalities for v=v₂/n.
Each word fixes a different input residue modulo 2^n since the two
lifts of any shorter prefix have opposite next parity. Thus the
initial d_i of different words differ modulo 2^n, and the second
terms vanish modulo 2^n. This gives the separation part of (3).

For the extra test the exponent difference (α−β)·w is a combination
of the k_i with sum of coefficients zero and norm at most H. Thus
it is zero or has absolute value greater than H. Group QP for an
h-only polynomial by these exponents. If any grouped coefficients
survive, the largest surviving exponent M gives a term of magnitude
at least a^M, while all smaller terms together have magnitude at most
R a^(M−H). This proves the required exact vanishing rule, even for
negative exponents.

Finally all generators have odd denominators. The logarithmic heights
of z and d_i are at most cn, that of X at most Bn, and those of h_i
at most cδn. Clearing the first group and X to degree m and the h_i
to their individual degrees in QP bounds every finite value by

    −v₂(Q)/n ≤ v(P) ≤ ((r+1)c+B)m + ceδ + log₂(R)/n.

Indeed the resulting nonzero integer has absolute value at most R
times the product of those height bounds in multiplicative form.
The stage intervals hold, and actual valuations satisfy all operation
rules. This supplies a candidate at the rejecting stage, impossible.

## Dynamical scope

On escape the boundary states are always distinct. On a cycle of
least period P the boundary period is P/gcd(P,n), so in the absence
of (1) it is at most K under the block and height hypotheses. More
generally a forced collision gives transient plus eventual least
period at most Kn. No claim concerns the complexity of deciding
convergence or the practical cost of the search.

The argument applies unchanged to the ordinary, mirror and +5 maps.
For example the mirror lap 5,7,10 and the +5 lap 23,37,58,29,46
each give a single repeated block at large multiples of the lap
length. Here the boundary period is one even though the orbit period
is larger. The sign of b never separates these examples.

Unlike [two words](TwoTiles.md), this permits any fixed alphabet
size but requires small spread. It includes the equal-weight regime
of [#85](https://github.com/AnarchoSystems/Collatz/pull/85).
A persistent nonzero weight gap such as one forces a rational
relative slope a or 1/a, which no field embedding can send to the
unit circle. This identifies the missing step for three words of
weights k and k+1 in arbitrary order.
