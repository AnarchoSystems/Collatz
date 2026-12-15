# A fixed number of equal-weight blocks forces a collision

**Informal paper proof, existential constants, no Lean verification.**
Fix odd integers a≥3 and b, and integers r,B≥1. On signed integers
halve even inputs and send odd y to (ay+b)/2. Read parity before
each step. There exist K,n₀ depending only on these parameters such
that for n≥n₀ and |x|≤2^(Bn) the following holds.

If the first K aligned blocks of n parity bits use at most r words,
all with the same number of ones, two of the states X_j at times
jn, 0≤j≤K, coincide. Only the initial height is restricted. Both
the words and their common weight may vary with x,n. Expansion is
allowed. This excludes one kind of structured escape. It gives no
conclusion for unequal weights or unrestricted escape.

## Repeated runs and the one-word case

Choose an integer c with 2^c≥a+|b|+4. Each step increases |y|+1
by a factor at most 2^c. A length-n word of weight k gives

    D X_(j+1) = A X_j + C_i,    D=2^n, A=a^k,

where i labels that word. We have |C_i|≤2^(cn) by induction since
the correction at time t stays fixed or becomes aC+b·2^t.
Each word fixes one residue of its input modulo D, different for
different words. Indeed the two lifts of a class to the next
binary modulus give opposite next bits by oddness of the numerator
slope, starting with the empty prefix.

If two runs of l identical successive labels (matching term by
term) start at i<j, then 2^(ln) divides X_i−X_j. Its absolute
value is at most 2^((B+cj)n+2). Thus l≥B+cj+3 forces equality.
For r=1 take i=0, j=1 and K=B+c+4. This generous estimate also
covers large a.

## Passing to a sequence field

Otherwise choose counterexamples with both K and n tending to
infinity. Pass to a fixed number of distinct words and rename
this number r. Enumerate them in lexicographic order in each
example. By successive extraction every fixed prefix of labels
stabilizes, defining a one-sided word w. If w is ultimately
periodic, pick fixed i<j with identical tails and use the finite
run test above. The needed prefix of length j+B+cj+3 stabilizes,
contradicting the counterexamples. These indices depend only on
this limit word, never on a later example.

Use the following sequences of rationals, with n denoting the
varying lengths, and v₂(2)=1.

    z = D/A,     R = −A x,     C₁,…,C_r,     A.

Diagonalize further over all polynomials over Q in these finitely
many generators. For each polynomial take a subsequence either
identically zero or everywhere nonzero with v₂ divided by n
convergent. This is possible since each generator has logarithmic
height O(n), hence so does any fixed polynomial, bounding absolute
valuation linearly. Here logarithmic height is log₂ of the maximum
absolute numerator and denominator in lowest terms. On the diagonal
each decision holds eventually, so the ring modulo eventual equality
is a domain. Form its fraction field E. Every nonzero element is
eventually defined and nonzero. Its valuation v is the difference
of the two finite limits for numerator and denominator. This is
well defined by cross multiplication. Products add valuations and
the ultrametric inequality passes to the limit for sums, with
v(0)=∞, including exact cancellation. Constants in Q are trivially
valued and v(z)=1.

Embed E in its completion. There the subfield F=Q((z)) of Laurent
series embeds by summation since the first nonzero term determines
valuation. Put F_i(Z)=Σ_{j≥0, w_j=i} Z^j. Unrolling gives

    R = Σ_i C_i F_i(z).                                            (1)

Indeed at depth t the remainder is −A X_t z^t with valuation at
least t, as X_t is an integer sequence expressible using the
generators for every fixed t. The analogous identity holds starting
at any fixed boundary.

## Comparison 1. Relations descend to algebraic series

Let k be the relative algebraic closure of Q(z) in F. We show
that relations on any finite tuple from F with coefficients in E
are combinations over Ek of its relations over k.

Choose a transcendence basis t₁,…,t_s of E over Q(z) from the
original generators. It stays algebraically independent over F.
For s=0 this is immediate. Otherwise suppose a relation of total
degree e≥1 over F exists. The monomials in t of total degree ≤d,
d≥e, span over F a space of dimension at most

    binom(d+s,s) − binom(d−e+s,s) ≤ e (d+s)^(s−1).

Indeed the relation times all monomials of degree ≤d−e gives
independent kernel vectors by injectivity of polynomial
multiplication. The inequality follows by telescoping.

Write the monomials as columns in any coordinates on that space
and choose a full-rank square minor of least valuation among the
nonzero ones. Its columns give a basis. By Cramer's rule every
column has integral coordinates in this basis (valuation ≥0),
since all replacement determinants vanish or have at least that
valuation. Each basis element itself has nonnegative valuation
since the generators do.

For precision, every generator has logarithmic height ≤Hn with
H=2c+B+2. Any nonzero rational polynomial in z,t of degree ≤d
in each variable has valuation at most (s+1)Hd. Clear the
denominator of each input to power d and clear the fixed rational
coefficients. The integer numerator is bounded by the coefficient
norm after clearing coefficients times 2^((s+1)Hdn). Divide by n
and pass to the limit for this fixed polynomial. This bound works
regardless of the sizes of its rational coefficients.

Set L=(s+1)H+1. Use as unknowns rational coefficients on all the
monomials above multiplied by z^j, 0≤j≤d. Kill the first Ld
coefficients of each integral coordinate. There are at most
Ld e(d+s)^(s−1) equations over Q and (d+1) binom(d+s,s)
unknowns. For sufficiently large d the latter exceed the former.
A nonzero solution gives a nonzero field element by independence
over Q(z) and transcendence of z over Q. Its valuation is at least
Ld, contradicting the height bound.

For clarity, k(t) is relatively algebraically closed in F(t).
For a rational function over F algebraic over k(t), specialize t
at points of k^s avoiding the denominator and the vanishing of a
nonzero equation coefficient. Its values belong to k by relative
algebraic closure. These points are Zariski dense even over F
since k is infinite. To descend the function, impose on a pair
of polynomials of the original degree bounds the linear equations
numerator = value times denominator at all these points. They
have coefficients in k and finite rank. A solution over F with
nonzero denominator thus gives one over k with nonzero denominator.
Cross multiplication and density give the same function.

Now Ek is finite separable over k(t). A primitive element's minimal
polynomial stays irreducible over F(t), since coefficients of any
monic factor would be algebraic over k(t) and thus in k(t).
Expand the coefficients of a relation in the power basis of the
primitive element. Each coordinate gives a relation over k(t).
Clear denominators and compare monomials in t using independence
over F. This yields the claimed decomposition into k-relations.

## Comparison 2. Two limits with the same past

A right limit u is a two-sided word obtained by centering w
at positions tending to infinity so every finite window stabilizes.
Suppose u and v are right limits agreeing at all negative indices.
Write Δ_i(Z) for the nonnegative-index generating series of the
difference of their indicators for label i. We prove that

    g₀ + Σ_i g_i F_i = 0   over k   implies   Σ_i g_i Δ_i = 0.      (2)

The idea is related to the right-limit method of
[Breuer and Simon](https://web.ma.utexas.edu/mp_arc/c/10/10-29.pdf).
Here the multipliers can be algebraic functions. We give the
boundary argument explicitly.

Regard the algebraic Laurent series g_i, including g₀, as complex
germs near zero. They converge on a punctured disk by the
convergent Puiseux theorem for algebraic functions. Continue them
along a common path inside the unit disk avoiding the finite sets
of poles and branch points, to a neighborhood of a small open
arc of its boundary. Only these coefficients need continuation.
The given identity persists on the inside by analytic continuation.

On the arc test the identity against a smooth compactly supported
function of angle times exp(−i m θ), taking radial limits first
for each fixed m. Here the imaginary unit in exponentials is
written i. For a series with bounded coefficients these boundary
values exist as distributions: integrate termwise, since Fourier
coefficients of the tests decay faster than any power by repeated
integration by parts. The same holds with the radial g_i in the
test because they converge smoothly there. Now take m along
the centers giving u. The g₀ term tends to zero. In each other
term the Fourier modes j−m have coefficients converging pointwise
to the bilateral label indicators of u. Absolute summability of
the Fourier coefficients of each test times its multiplier allows
the limit. Subtract the analogous result for v. The negative
modes of the indicator differences cancel before multiplication.
Hence the holomorphic function Σ_i g_i Δ_i on the inner sector
has zero boundary distribution on the arc.

Here is a local uniqueness proof to avoid any pointwise boundary
assumption. In the coordinate ζ=θ+i y with Z=exp(iζ), y>0,
each Δ_i has a second primitive continuous up to the arc. Divide
its positive Fourier coefficients by minus the squared frequency,
and integrate the constant twice. Uniform convergence follows
from the summable squares of reciprocals. Multiplication by a
holomorphic g preserves this property locally: for such a primitive
U, write g U''=(gU)''−2(g'U)'+g''U. Continuous holomorphic
functions on an inner rectangle continuous up to its edge have
primitives continuous there by integration on straight segments.
Consequently our sum has a continuous second primitive on the
sector in these coordinates. Its boundary trace has zero second
derivative as a distribution, by integrating by parts twice on
horizontal lines and passing to the edge. The trace is affine.
Subtract that affine function of ζ and reflect across the real
interval by Schwarz reflection. The extension vanishes on the
interval, hence identically. Taking two derivatives proves local
vanishing of the sum. Continue back along the original path to
get (2) as an identity of Laurent series.

## Returning to the integers

Apply comparison 1 to (1) on the tuple (1,F₁,…,F_r), then
comparison 2 to each resulting algebraic relation. Recombining
gives Σ C_i Δ_i=0 in the completion. If u and v have different
current labels, choose fixed positions p,q of w exhibiting their
respective first two forward letters. Such positions exist by
the definition of a right limit. The two tail identities starting
at p,q agree with the corresponding right-limit series through
degree one. Since all C_i have nonnegative valuation, subtraction
gives v(A(X_p−X_q))≥2. But v(A)=0. Thus either the states coincide
eventually or their actual differences have v₂ at least 3n/2
for all sufficiently late examples. Both possibilities give equal
residues modulo 2^n, impossible for the stabilized distinct blocks.

It follows that the past determines the current label on right
limits. In fact there are a finite memory length h and a cutoff
after which equal h-letter pasts in w always give equal current
letters. Otherwise choose pairs of centers beyond 2h with equal
h-letter pasts and differing current letters for each h, then
extract two right limits simultaneously by finite-alphabet
diagonalization. This contradicts what was just proved. The
successive h-letter windows therefore eventually evolve by a
deterministic map on a finite set. This forces ultimate periodicity
of w, already excluded by the repeated-run test. This proves the
theorem without computing a uniform period or a numerical K.

## Consequences and controls

* **Escape.** At every eligible scale an escape must use more than
  r words among the first K blocks or have different block weights.
  Neither alternative is excluded in general. Equal weights make
  the ratio z common to every label in (1). For two types
  [#82](https://github.com/AnarchoSystems/Collatz/pull/82) uses
  a different argument permitting unequal weights.
* **Cycles.** The collision bounds the preperiod and eventual
  period by Kn steps on the stated hypothesis. A cycle of period p
  can have a single block whenever n is a multiple of p, with
  X₀=X₁. This includes the mirror cycles through 5 and 17 of
  lengths 3 and 11, and the +5 cycles through 19 and 23 of
  length 5, checked by direct iteration. No sign separation occurs.
* **Uniform shifts.** Suppose a non-ultimately-periodic target
  admits aligned tilings by ≤r equal-weight words at lengths n
  tending to infinity with bounded successive ratios. Suppose
  also every interval of length U l contains every length-l
  factor for some fixed integer U. Choose the first such scale
  above log₂(|x|+1) and the threshold for B=c+2. Skip less
  than n steps to align from any shift. The input then meets
  the height bound. A match of K whole tiles forces periodicity
  from their end with period ≤Kn. Another U Kn bits are impossible:
  there are more than Kn factors of length Kn, since otherwise
  the count starting at one for length zero would fail to increase
  at some length, giving deterministic extension and ultimate
  periodicity. This gives O(1+log₂(|x|+1)) uniformly over shifts.
  For primitive uniform substitutions with letter coding, the
  interval condition follows by taking a common iterate containing
  all legal adjacent pairs in every image, then inflating until
  tiles have length at least l. Every length-l factor fits in
  two such tiles. Every sufficiently long interval contains a
  whole inflated common iterate, at cost O(l). Equal coded
  weights at the chosen scales must still be checked separately.
  Compare [#80](https://github.com/AnarchoSystems/Collatz/pull/80)
  for a drift condition allowing unequal weights.
