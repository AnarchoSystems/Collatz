# Oscillations and a natural boundary for first smaller meetings

**Paper proof.** T halves evens and sends odd x to (3x+1)/2.
Let H(x) be the least i≥0 for which T^i x is visited at any date
by a smaller positive start, or infinity if none. Write

    d_t = dens{x : H(x)>t},   α = log₃ 2,   ρ = 2^(H₂(α)−1),
    F(t) = ρ^t (t+1)^(−3/2),  β = ln(α/(1−α)).

Natural densities are taken first. Then for a positive, bounded,
nonconstant, left-continuous function Φ of period one,

    d_t = F(t) (Φ(−αt) + o(1)).                                    (1)

The profile is bounded away from zero. Section 6 identifies the
limiting source law and relates its defining set to escape. Neither d_t/F(t) nor
d_{t+1}/d_t converges. The series Σ d_t z^t has the circle
|z|=1/ρ as a **natural boundary**, although it converges absolutely
there. The same boundary holds for the generating function of the
individual meeting masses by differencing.

[Weaver 178](https://rstation.ai/problems/collatz/papers/178)
gives the inverse-gain law and the two-sided order F(t).
[Meeting atoms](meeting-atoms.md) studies exact dates.
[PR 213](https://github.com/AnarchoSystems/Collatz/pull/213)
localizes competing paths near the ends of an excursion for
finite-sample transfer. Here a uniform version for reverse records
gives a countable set carrying the jumps of the limiting law. The
frequency support of those jumps gives the natural boundary.
[Bell and Lagarias](https://arxiv.org/abs/1408.6884) use the
ancestor integers of a fixed target as exponents. Our exponents
are observation times and the coefficients are densities.

I include an argument for nonvanishing so the oscillation claim
does not require assuming the manuscript lower bound.

## 1. Random-walk factors

For bits in forward order put S_j=A_j−αj where A_j counts ones.
Use independent bits of probability α (the tilt) unless otherwise
specified. Gain is 3^S_j. The fair likelihood relative to the tilt
through t is ρ^t exp(−β S_t). Write f(j)=(1+j)^(−3/2) and
c=(2π α(1−α))^(−1/2).

Use the walk S and its reflection −S. For either sign let q_j^±(v)
be the probability of strict positivity through j with endpoint v,
starting at zero. Include q_0 as unit mass at zero. Set

    U_±(v) = Σ_{j≥0} Σ_{s<v} q_j^±(s).

These are left-continuous pure jump functions, zero for v≤0.
Here and below a pure jump increasing function means the cumulative
mass of an atomic measure. For either walk, survival from u≥0 above
or at zero and landing in [v,v+1), v≥0, costs

    O((1+u)(1+v) f(j)).                                           (2)

Use the first and reversed last thirds for survival and binomial
concentration in the middle. For the reversed third start at v+1.
Survival through l steps costs O((1+u)/√l), by stopping on exit
from [0,√l]. The ordinary martingale bounds upper exit probability
and the square martingale bounds expected exit time by O((1+u)√l)
for u≤√l, using bounded overshoots. Exit has a geometric tail on
blocks for fixed l. In particular U_±(v)≪(1+v)² on v≥0.

Uniformly for bounded v>0 on the appropriate length-n lattice,

    q_n^±(v) / f(n) = c U_±(v) + o(1).                            (3)

Here is a short derivation using the Spitzer factorization.
Use formal time series with convolution of height measures.
Splitting an unconstrained path at its unique minimum gives
Q_- reflected in height times Q_+ equal to (1−zP)^(-1), where
Q_± have coefficients q_n^± and P is the step measure. Indeed
read the initial part backwards with signs reversed. No two
partial sums tie by irrationality. Taking formal logs, the
positive-height terms all come from log Q_+. Differentiating gives

    n q_n^+(v) = Σ_{j<n} Σ_{s<v} q_j^+(s) Pr(S_{n−j}=v−s).

For fixed j the last probability times √n tends uniformly to c
by Stirling, since the lattice condition is automatic. After
multiplying by √n the tail j>K is O_B(1/√K) for 0<v≤B by (2)
and the binomial bound, splitting at n/2. Reflect for the other
sign. Finite check: clearing the common bit weights and computing
q by a one-step count recursion, this identity agreed at all
positive endpoints for lengths 1 through 150 (4255 original and
7220 reflected comparisons, sign by comparing 3^a with 2^j).

For a fixed u>0 and bounded v>0 with v−u on the length-n lattice,
the probability of going from u to v staying strictly positive is

    f(n) (c U_−(u) U_+(v) + o(1)).                                 (4)

To see this split again at the minimum. Its depth h below u and
the final rise r obey h<u, r<v and r−h=v−u. For split time j
the weight is q_j^−(h) q_{n−j}^+(r). The middle K<j<n−K costs
O(f(n)/√K) by (2), with constants for bounded heights. For j≤K
use (3) on the rise. Expanding U_+(v−u+h) counts pairs of short
pieces with depths h and rises r' satisfying r'−h<v−u.
For n−j≤K the opposite strict inequality results by (3) on the
depth. In both expansions discard the other short length above K
at cost O(1/√K) in the coefficient. Equality for two lengths ≤K
would force their sum to be n by irrationality. This gives the
product including both zero-length atoms. The argument works
even as v approaches a jump.

For a fixed initial word P and terminal word B (the latter read
backwards), define

    ν(P) = Pr(P) 1_{S_i(P)>0 for 1≤i≤|P|} U_−(S_|P|(P)),
    μ_v(B) = Pr(B) 1_{max_{0≤i≤|B|} S_i(B)<v} U_+(v−S_|B|(B)).

Use ν(empty)=1. These are consistent cylinder measures, ν a
probability and μ_v of mass U_+(v). Indeed for S_t=v attainable
and bounded positive, (3)–(4) give

    Pr(S_i>0 through t, S_t=v, ends P,B) / f(t)
                  = c ν(P) μ_v(B) + o(1).                         (5)

The final suffix is peeled off by subtracting its increments from v.
For consistency sum over a one-bit extension, taking attainable v
tending to any prescribed positive height from below by irrational
rotation. The displayed cylinder expressions are left-continuous.
The measures μ_v increase with v, by the cylinder formula.

## 2. Source and terminal tests

A reverse word at y uses E(y)=2y and O(y)=(2y−1)/3 when legal.
With j letters and b odd inversions its endpoint is

    (y−C)/g,   g=3^b/2^j,   C=Σ_{odd inverse steps i} g_i/3,         (6)

where g_i are prefix gains. Legality fixes one class modulo 3^b,
by composition. Legal paths at positive integer roots stay positive.
Call a reverse word a record if its gain strictly beats each proper
prefix gain. Include the empty word. Forward, a record is exactly a
strictly positive walk through its entire length.

In natural density the forward parity bits are fair by binary
lifting, independently of the ternary digits of the start by CRT.
At fixed clocks all comparisons stabilize on finite residue cells
as x grows, by affine arithmetic. In particular H>t requires
S_i>0 through t, since any lower state can itself be the visitor.
Given the forward word to y=T^t x, the terminal class of y modulo
3^A_t is fixed. Conditional on it y has Haar-uniform remaining
ternary digits. This follows by increasing the start by 2^t,
which increases y by 3^A_t.

Define the **initial** test on ν times independent ternary Haar
source digits. At every finite i, forbid any finite path to T^i x
from a smaller positive source, in the stabilized cell sense above.
Call its probability E₀. Write E_{K,M} for the probability using
only i≤K and visitor lengths ≤i+M.

For the **terminal** test use a path from μ_v as a reversed parity
sequence. Its first j symbols fix a compatible root modulo 3^A_j
by (6). Almost surely it contains infinitely many ones: a specified
tail of zeros has zero mass by the exponential bit weights and
quadratic bound for U_+. This defines a ternary root. Write R_K
for the maximum log₃ gain of any legal word there of length ≤K
and R for the supremum over all lengths. Define

    D_*(v) = μ_v{R<v},       v>0,     D_*(v)=0 for v≤0.

Here R is a function of the path alone. The following tightness
property is important. Without it the supremum could produce a
continuous part of the threshold law.

## 3. Long reverse records

For each fixed B>0,

    μ_B{some legal record has length ≥K} ≪_B 1/√K.                 (7)

We give the argument, adapting the biased synchronization estimate
of PR 213. Consider a tilted excursion of length t ending in (0,B].
Work with any compatible positive integer realization, arbitrarily
large at the given clocks. Suppose a second path of length j ends
at the same state and is a record read backwards. Denote the main
start by x and the other by w. Let a,b be their counts. Set

    L=(t−j)_+,   I=(j−t)_+,   U=T^L x,   V=T^I w,
    h=A_L(x)−A_I(w)−(a−b).

First suppose j≤t and b≤a. No lower bound on w/x is required.
The aligned count gap starts at h and ends at zero. Let m≤t−L
be the first aligned date with zero gap and equal states. We have

    S_L−B ≤ h ≤ A_L,       |h|≤m,

since h=S_L−S_t+(b−αj). For a state Z write
c_Z(i)=T^i Z/g_i(Z)−Z. From the forward record property,
c_V(i)≤i/3 here (I=0), and c_U(i)≤i 3^S_L/3 by the main
prefix floor, using the reciprocal forward gains in (6).
Equality at m gives

    V=3^(−h) U + Δ,   Δ=3^(−h)c_U(m)−c_V(m),   |Δ|≪_B m.           (8)

Condition on the first L main bits. As U varies in one class
modulo 3^A_L, only O_B(m+1) offsets in (8) are possible for
each h: their fractional part is fixed. We test each affine pair
on the unread bits, without conditioning on a successful meeting.

Here is the bound for a first synchronization at m≥1 for one
candidate. Regard the affine equation in the binary integers
(denominators are odd). At aligned time i the second state is
affine in the first with slope 3^(−h_i) and known intercept, where
h_i is the current count gap. Thus whether their parities differ
is predictable, as the slope is odd. At such steps the gap moves
up with probability α>1/2 and down otherwise. The main bits are
fresh under the unrestricted tilt. With at least m^(1/4) mixed
steps, return to zero costs O_B(exp(−c₁ m^(1/4))) by the biased
walk tail summed over move counts, since h≥−B. Predictable
sampling can be continued with fresh bits after the window.

With fewer moves, |h|≤m^(1/4) is necessary. Some run of identical
parities before m has length q≫m^(3/4). At the start i of the
run, agreement forces equal states modulo 2^q. If h_i≠0 the
congruence costs at most α^(q−O(m^(1/4))) since
ν₂(3^|h_i|−1)=O(m^(1/4)) and each residue prescribes that many
bits up to the valuation loss. If h_i=0 the difference is a
nonzero integer at any physical example by first synchronization.
By (8) its magnitude is O_B(m g_i(V)), since at equality of counts
g_i(V)=3^h g_i(U). Outside tilted cost O(exp(−c₂ m^(1/3)))
all log gains of U through m are ≤m^(2/3) by a centered walk
maximal bound. This precludes divisibility by 2^q for large m.
Summing over i gives a necessary parity test of probability
O_B(exp(−c₃ m^(1/4))). This also works for an existence claim
over all compatible physical lifts: the congruence uses only the
run bits and at gap zero the intercept is fixed by the past.

By (2) reaching S_L≤m+B costs O_B((1+m)² f(L)). After the
alignment test the height is O_B(1+m), so finishing the excursion
at height ≤B costs O_B((1+m) f(t−L−m)). Including the choices
of h and Δ gives the bound

    C_B (1+m)^5 exp(−c₃ m^(1/4)) f(L) f(t−L−m)                    (9)

for fixed L,m, allowing m=0. When L,j≥K, summing gives
O_B(f(t)/√K). Indeed for m<K/2 both arguments of f are ≥K/2.
Split the convolution at half and use Σ_{i≥K/2} f(i)≪1/√K.
For larger m use the full convolution O(f(t−m)) and
f(t−m)≤(1+m)^(3/2) f(t).

To deduce (7) first test record lengths K through a fixed N,
reading a fixed W terminal letters and requiring ≥N ones there.
For t sufficiently large the test is determined and b≤a.
Such legal words always lift to physical paths by (6). Apply
(9) summed as above and (5) with empty initial word along
attainable heights tending to B from below. Let W then N grow.
This proves (7). Thus R is attained almost surely under every
μ_B, as a maximum of a finite list of records.

Two variants will be used. If a legal gain first crosses the
main gain at length j≤t−K, its height is at most S_t+1−α,
so b≤a for K≥1. And if t<j≤t+M, with the same overshoot bound,
then I≤M, h is bounded in terms of B,M and h≥−O_M(1).
The fractional parts in (8) now have at most O_{B,M}(1) choices.
The bound c_V(i)≪_M i follows by the record prefix floor and
g_I(w)≤(3/2)^M. Thus (9) holds with constants depending on B,M.
For j=t the same argument works for an equal-gain record. In
particular m>K costs o_K(1)f(t) at fixed B,M, by full convolution.

## 4. Factorization of the leading term

First use only visitors through t+M to y. The resulting density
differs from d_t by O((M+1)F(t+M)). Indeed the half-drop count
through J=t+M is O(F(J)) by (2), tilting and the floor S_i≥−1
in the density limit. If a smaller visitor was missed, take its
last w<x. All subsequent states through arrival are ≥x. Thus
w≥x/2 and w passes the half test through J. Set aside x also
passing that test. Otherwise the visitor falls below w within M
steps of arrival, so for the same w all such arrival clocks lie
in a span <M. Each clock determines at most one x since one of
two distinct starts would violate the visitor cutoff. This is the
[PR 212 clock bound](https://github.com/AnarchoSystems/Collatz/pull/212).
Letting M grow also proves existence of d_t.

On excursions ending at v=S_t≤B the following two tests suffice
up to tilted error o_{K→∞}(1) f(t) at fixed B,M, for t large.

1. Pass the initial test through 2K with visitor allowance M.
2. At y have R_K<v.

A failed test gives a smaller visitor by appending the common tail
or using (6) at fixed clocks (t>K). Conversely take a reverse word
giving a smaller source within the cutoff. It must beat the main
gain or tie it with larger correction, in the stabilized comparison.
In the first case stop at the first strict crossing, and in the
second take the tied word unless a proper prefix already crosses.
These are records, since equal gain forces identical length and
count. For K<j≤t−K use (9) with L≥K, summing as in (7).
For the remaining j>t−K the same bound leaves only m≤K, up to the
stated error. Then the meeting already occurs at original date
L+m≤2K with visitor clock I+m≤L+m+M, failing the initial test.

For fixed K the terminal test can be read from W reversed bits
when they have ≥K ones. The exception has arbitrarily small
tilted cost relative to f(t) as W grows: the last W bits have
exponentially small chance of fewer ones, and by (2) reaching
the required height ≤B+W at t−W costs O_B((1+W)² f(t−W)).
The analogous μ_v error tends uniformly to zero by domination
by μ_B. Only the initial test needs extra ternary source digits,
independent by CRT. Hence (5) gives for these two tests together,
at v, after dividing by f(t), the leading term

    c E_{2K,M} μ_v{R_K<v}.

The errors after taking t large can be made arbitrarily small by
increasing W. By (7) the replacement of R_K by R is uniform for
v≤B. Send K to infinity at fixed M and then M to infinity.
Heights above B may be removed at cost o_{B→∞}(1) F(t) under
the fair law by (2) and the exponential likelihood. This proves
(1) with

    Φ(q) = c E₀ Σ_{l∈ℤ} exp(−β(q+l)) D_*(q+l).                    (10)

The series converges locally uniformly by D_*(v)≤U_+(v) for v>0
and vanishing for v≤0. No equidistribution of parity words beyond
a full period is used.

## 5. Why the answer is nonzero

Here are details to avoid inferring positivity from a formal
factorization. Under μ_1 the supremum R is finite by (7), and
μ_1 has mass ≥1. Choose a large integer B with D_*(B)>0.
Take t large and one attainable endpoint v in [B,B+1).
For any fixed K the tilted mass of excursions to v with no
reverse record at y of height ≥v through K is at least

    (c D_*(B)−o(1)) f(t)

in liminf after the terminal approximation in §4, by monotonicity.
The mass admitting a first crossing between K and t−K is
O_B(f(t)/√K) by (9). Thus for a sufficiently large fixed K
there are ≫_B f(t) in tilted probability with no gain ≥3^v
through t−K. For these lengths the test depends only on the
word: at first crossing b≤a, so legality needs no further digits.

We may also bound the main forward offset c_x(t) by a fixed
constant. Indeed on excursions at this endpoint its unnormalized
tilted expectation is O_B(f(t)): sum the reciprocal prefix gains
3^(−S_i) using (6), and for S_i in [l,l+1) apply (2) on both sides
at cost O_B((1+l)² f(i)f(t−i)). Sum over l and i and use Markov.
There are therefore ≫_B 2^(θt) f(t) selected words by their common
tilted weight. Their terminal classes mod 3^a have bounded
multiplicity. At one large representative y, the sources all lie
within bounded distance of y/3^v and each source fixes its word.

Consequently ternary Haar mass ≫_B F(t) has a gain maximizer of
length >t−K. To justify this use the following density identity
from Weaver 178. Let G and L be the largest gain and its length
at a Haar root, including the empty word. Then

    d_j = ∫ G 1_{L=j} dπ,                                          (11)

where π is ternary Haar. Indeed each record of length i has
gain-weighted mass 2^(−i), and there are O(2^i F(i)) by (2)
and tilting. The sum is finite, so the maximum exists almost
surely and dominates the truncated maxima integrably. At a finite
visitor cutoff ≥j choose the largest gain, breaking ties by largest
C in (6). The winner is unique by forward determinism. On every
residue class for large y it gives exactly the smallest source,
and for length j its source cutoff X corresponds to y≤GX+O(1).
This counts protected starts by their targets as each has only one
target at j. Pass to the limit by the clock bound and dominated
convergence. This proves (11) and d_j≪F(j).

Thus Σ_{j>t−K} d_j ≫_B F(t). Discarding j>t+K' for sufficiently
large fixed K' costs less than half by the upper bound. Monotonicity
then gives d_{t−K}≫F(t), so E₀>0 by (1),(10). Also Φ is bounded
below uniformly by using one term with q+l in [B,B+1).

## 6. What the source law says about escape

Write E for the initial test set of §2 on binary and ternary source
digits, using the parity bijection for the binary coordinate and
including the positive prefix condition. It is closed: each failed
finite test is a union of cylinders. We proved (ν×π)(E)=E₀>0.
For any fixed finite cylinder filter A on the source, the conditional
density of A given H>t converges to

    (ν×π)(A ∩ E) / E₀.

Indeed the proof of (10) with this filter simply replaces the early
factor E₀ by (ν×π)(A ∩ E), and the oscillating common factor is
bounded below. This gives a phase-independent initial law even
though the total surviving density oscillates.

The positive integers on the diagonal of E (same integer in both
completions) are in bijection with the escaping components.
Here components identify starts whose forward paths meet.
For an actual integer every ternary-legal reverse word lifts
positively. At a meeting the stabilized source comparison forbids
exactly a path of higher gain than the original, or one of equal
gain from a smaller start. Indeed the competing source is affine
in the original on the cell, with slope original gain divided by
competing gain. At slope one the difference is constant. An eventual
cycle fails the gain condition by comparing the same start before
and after a complete lap, whose gain is below one by (6).

On any escaping component use the argument of
[PR 207 §1](https://github.com/AnarchoSystems/Collatz/pull/207).
The limit h(x)=lim T^i x/g_i(x) exists and is finite: the product
correction converges by dyadic summation of reciprocals, using the
O(Y^0.95) bound on distinct orbit states through height Y from
[logarithmic digits](logarithmic-digits.md). At a meeting each
source's h times its gain to the common point equals h there.
Thus the higher-gain test selects the minimizers of h, which exist
since h(x)≥x. The equal-gain test selects the smallest minimizer.
It passes the prefix condition by comparison with the empty path.
This proves the bijection. The diagonal is countable and has zero
product measure, so positivity of E supplies no diagonal point.

## 7. Jumps and the circle of singularities

The increasing function D_* is left-continuous. For u increasing
to v the measures μ_u increase to μ_v even in total variation
by their total masses, and the threshold uses a strict inequality.
Its entire increase is atomic on

    Λ = {b−αj : j≥0, 0≤b≤j integers, b−αj≥0}.

Indeed for 0<u<v≤B,

    D_*(v)−D_*(u) ≤ U_+(v)−U_+(u) + μ_B{u≤R<v}.

The two measures on the right are atomic there by definition and
(7). Include a possible atom at zero. Thus write
D_*(v)=Σ_{h<v} a_h with a_h≥0 on Λ. At least one a_h is positive.
Equation (10) is left-continuous and has a positive right jump at
each corresponding phase. In particular d_t/F(t) has distinct
subsequential limits by irrational rotation. If d_{t+1}/d_t
converged, the positive two-sided bounds force its limit to be ρ.
Then Φ(q−α)=Φ(q) by approaching any phase from the left in (1),
forcing constancy by density and left continuity.

Finally the Fourier coefficient at integer k is

    Φ̂(k) = c E₀ A(exp(2πi kα)) / (β+2πi k),
    A(z) = Σ_{h=b−αj in Λ} a_h exp(−βh) z^j.

This follows by integrating (10) and summing the jumps. Each h
has unique b,j. The series for A converges absolutely on the
closed unit disc by polynomial growth of U_+. It is nonzero and
cannot vanish on a boundary arc by Schwarz reflection. Therefore
the points exp(2πi kα) with Φ̂(k)≠0 are dense on the circle.

Write D(z)=Σ d_t z^t. At z=r exp(2πi kα)/ρ one has

    lim_{r↑1} √(1−r) z D'(z) = √π Φ̂(k).

Indeed the Cesàro mean of Φ(−αt) exp(2πi kαt) is Φ̂(k) by
equidistribution and Riemann integrability (bounded variation
on one period). Apply partial summation with weights r^t/√t,
whose sum is asymptotic to √π/√(1−r). A zero-mean remainder
has partial sums o(t), hence contributes o(1) after normalization.
The o(1) in (1) is harmless by absolute values. Thus the derivative
is unbounded radially at a dense set, proving the natural boundary.

**Limits.** The law describes a population of growing finite
observations. A least member of an escaping component or a
nontrivial cycle component would have H infinite and can be missed
by every density here. The parity drift mechanism persists with
odd translations −1 and +5. Positivity of every inverse lift and
the treatment of small sources would need separate checks there.
This argument gives no exclusion of either type of counterexample.
