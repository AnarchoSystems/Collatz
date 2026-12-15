# A first meeting before descent at each sufficiently large clock

**Paper proof, pending independent checking.** Let T halve an even input
and send an odd input x to (3x+1)/2. Write D(x) for the first time below
x and H(x) for the first time the path from x hits any point on the
complete orbit of any positive integer less than x. Time zero is allowed
on both sides. Missing times are infinite. Put

    λ = log₂ 3,  α = 1/λ,  p = 1−α,  h = H₂(α),
    ρ = 2^(h−1),  f(n) = (n+1)^(−3/2),  F(n) = ρ^n f(n).

Here H₂ is binary entropy. For every sufficiently large integer t,

    dens{H=t<D} ≍ dens{H=t} ≍ F(t).                             (1)

These are natural densities, taking the sample limit first. Constants
are absolute. The lower bound even allows the smaller visitor to use
a fixed number K of consecutive odd moves. No leading constant, uniform
finite-sample version or conclusion for a particular infinite orbit
is asserted.

[Weaver, rStation 178](https://rstation.ai/problems/collatz/papers/178),
§§2–3, gives the tail order, leaving the matching individual atom lower
bound open. I use that paper's inverse-gain setup and squared crossing
bound, and extend the bridge veto of
[rStation 176, §5.4](https://rstation.ai/problems/collatz/papers/176).
The killed-walk argument follows the approach of
[rStation 28](https://rstation.ai/problems/collatz/papers/28).
Details are included below. The new points are simultaneous control of
**sums** of inverse gains after an affine change of root, adjusting
the exact length by shortest paths, and protecting a prescribed winner
against longer arrivals by counting possible integer offsets.

## 1. Target construction

At a root y in the ternary integers use inverse letters E(y)=2y and
O(y)=(2y−1)/3, the latter legal when y ≡ 2 mod 3. Use Haar probability
π (uniform residues at all precisions). For a word of length n with b
letters O the gain is g=3^b/2^n. Its endpoint is

    (y−C)/g,    C = (1/3) Σ g_i,                                (2)

where the sum uses prefix gains immediately **after** each O. This
follows by substitution. Legality fixes exactly one class mod 3^b.
On that class the endpoint is Haar uniform, by the unit slope after
parameterizing the class. These facts follow inductively, also for
words stopping immediately on O number b. At positive integer roots
all legal inverse words give genuine positive integer paths.

For N=t−1 we will construct a set of roots of mass ≫ F(N) with

* y ≡ −2 mod 3^K, for a sufficiently large **fixed** K,
* a unique inverse word maximizing gain, of length N, with gain
  B in a fixed interval strictly inside (2, 2(3/2)^K).

For large even integer roots this suggests that the least ancestor x
is about y/B and first reaches y at N. Then y/2 is still above x,
but K odd inverses from y/2 are legal and give a source below x.
Section 6 justifies this passage with unrestricted visitor clocks.

## 2. A shortest path and an exact extension

For any unit root let n_b be the shortest length stopping on O number
b, with n_0=0. Then

    1 ≤ n_(b+1)−n_b ≤ 4.                                       (3)

Indeed at a unit one or two steps suffice for the next O. If an
existing shortest path ends on a multiple of three, inserting two E
just before its last O changes its endpoint u to 4u+1, a unit.
Truncation gives the other inequality. In particular n_b depends only
on the root mod 3^b.

Suppose on such a class through b≥1 all legal paths through at most b
odd inverses have C ≤ D₀ and gain ≤ D₀, with D₀≥1. Suppose n=n_b<N,
m=N−n and

    B = (3^b/2^n)(3/2)^m ≥ 100 D₀.                             (4)

Select a shortest path and require its endpoint to be −1 mod 3^m,
so that m more O are legal. The new endpoint u is Haar uniform.
Require also u ≡ 0 mod 3. These restrictions cost 3^(−m−1).
We show that on at least 3% of the remaining class this extended
word is the unique maximizer.

Until odd depth b the bound is D₀. Through depth b+m a path after
its first b odds can gain at most another (3/2)^m, with strict
inequality for shorter odd continuations. Thus only ties at depth
b+m and later improvements need attention.

Let y₀=C₀−g₀, with C₀,g₀ from the chosen shortest path. It gives
endpoint −1, so it remains at −1 through all m extra O. It is a
dyadic rational of denominator dividing 2^n by forward composition,
lies in the specified class through depth b+m, and |y₀|≤D₀.
The varying root is y=y₀+B(u+1). For any rival stopped at b+m
its length is N+j, j≥0, and its endpoint is

    2^j(u+1) − l,      l = (C−y₀) 2^j/B.

Here l is an **odd integer**. At y₀ the final denominator 3^(b+m)
cancels by legality and the dyadic denominator has cleared before
the last O (N>n). Before that O the state is integral, so its
output is odd. Writing δ=D₀/B≤0.01 gives

    −δ 2^j ≤ l ≤ (1+2δ) 2^j.                                   (5)

Indeed C through the first b odds is at most D₀. After those odds
the remaining m letters O have at most j intervening or preceding E.
Dividing their contribution in (2) by the final gain bounds it by
2^j Σ_{i=0}^{m−1}(2/3)^i / 3 ≤ 2^j.

For j=0 the only l is 1. A tied path with this same endpoint must
be identical, by forward determinism on positive integer lifts.
There is no further O from u even after any E. For j=1 again only
l=1 is possible, giving 2u+1 ≡ 1 mod 3.

At a Haar root the probability of some gain strictly exceeding a≥1
is at most a^(−2). Indeed at first crossing, the disjoint bit words
under independent letters of probabilities 3/4 for O and 1/4 for E
have probabilities 3^(−b) g², where 3^(−b) is their legal mass.
Conditional on a fixed unit residue mod 3 the bound is at most
(12/5)a^(−2) for residue 2 and (3/5)a^(−2) for residue 1. Sum over
the first O at lengths 1,3,... or 2,4,..., respectively, using
the uniform endpoint and Σ(3/2^i)² on these lengths. For a required
remaining gain below one the same upper estimate is trivial.

Given u ≡ 0, each rival endpoint is uniform on its residue class.
At j≥2 there are at most (1+3δ)2^(j−1)+1 odd choices in (5).
Further improvement therefore has probability at most

    (3/5)/4 + (12/5) Σ_{j≥2} [(1+3δ)2^(j−1)+1]4^(−j)
    = 0.95 + 1.8δ ≤ 0.968.

This proves the claim without independence between rivals.

## 3. Critical bridges and a uniform bound after changing roots

Under independent forward parity bits of odd probability α let
S_i=λ times the number of odds through i minus i. Use the same
notation for the displacement of an inverse bit word. We use the
following elementary estimate. For either sign of the centered walk
started at x≥0, the probability of staying nonnegative for n steps
and finishing in [y,y+1] for y≥0 is

    ≪ (1+x)(1+y) f(n).                                         (6)

Indeed binomial point masses are O(1/√n) by Stirling. Survival alone
costs O((1+x)/√n). To see this, stop at the first negative height or
n. The negative overshoot is bounded by 1, so survivors ending above
ε√n cost at most (x+1)/(ε√n) by the stopped mean. Those ending lower
cost at most survival to floor(n/2) times O(ε+1/√n) by the independent
remaining sum. Induct with ε small and n large. Now split into thirds.
Use survival in the first third, reversed survival in the last third
from y+1, and the unconstrained point bound in the middle. This proves
(6), absorbing bounded n into the constant.

Take length N and r=ceil(αN). Retain forward words with r odds, all
S_i≥0, and

    L = (1/3) Σ 2^(−S_i) ≤ C₁

where i runs over times immediately before odd moves. These bridges
have probability ≫ f(N) for a fixed sufficiently large C₁. Indeed
the endpoint probability is ≍1/√N, and rotating at a minimum gives
at least a 1/N share staying nonnegative. The expectation of L on
this event, with indicator included, is O(f(N)) by (6) on either
side of i, summing over heights with weight 2^(−S_i), and using
Σ f(i)f(N−i) ≪ f(N). The bridge from x ends at v=2^(S_N)(x+L).
It begins odd. On each terminal class v mod 3^r at most floor(C₁)+1
bridges occur, since the candidate x for a common large lift varies
in an interval of length C₁ and determines the word.

**Uniform estimate.** Let w be any affine function of v with ternary
unit slope and ternary integral constant. For A≥1, the probability
of retained bridges for which some inverse path at w through at most
r odds has gain or C exceeding C₂ 2^A is

    ≪ (1+A)^c p^A f(N)                                         (7)

for absolute C₂,c. The probability here is unconditional (intersection with retention).
The estimate is uniform over the affine function.
Only its action as a permutation modulo each 3^b is needed.

Here are details. Stop a bad inverse path either on first crossing
of S>A or on an excessive number of visits at O times to a strip

    A−j−1 < S ≤ A−j,     j=0,1,...

while still below or at the barrier. Excessive means more than
2^(j/2) visits to that strip. If neither event occurs, (2) bounds
C by a constant times 2^A, and E cannot increase gain.

At fixed odd depth b, the sum of Bernoulli-α probabilities of crossing
words is O((1+A) f(b)) by (6) up to the penultimate step. There are
boundedly many lengths since the crossing height is in (A,A+λ−1].
For the strip event at fixed b,j the corresponding sum is

    ≪ (1+A+j)^c 2^(−2j) f(b).

Indeed the final height fixes length up to bounded ambiguity. Apply
the fourth moment bound to the number of visits, allowing visits at
all dates. For the fourth moment with the barrier and terminal strip
indicators, order the four marked visits, allowing coincidences.
Apply (6) to the reflected walk A−S on each of the five successive
pieces including the last piece to the endpoint. All marked heights
are in [j,j+1], so their factors cost only a fixed polynomial.
At each fixed time there are boundedly many possible heights in
the strip. The fivefold convolution of f is O(f) and length is ≥ b.
Division by 2^(2j) proves the estimate.

To transfer this count to bridges, for each b and event type (including
j) choose one bad word per bad residue mod 3^b. The corresponding
v residue is fixed. Write H for the length of the actual reversed
bridge suffix through odd number b, m'=N−H, d=S_N in [0,λ),
and z=λ(r−b)−m'≥0. The suffix displacement is d−z. Its forward
offset in starting units is at most C₁ 2^z by resetting height to
zero. Thus at fixed H and residue there are O(2^z) possible suffixes
by the same common-lift argument as above. Their individual bit
probabilities divided by that of the chosen bad word are at most

    p^(A−j−1+z−d),

since the odd counts agree and the length difference is the bad
displacement minus d−z. Take j=0 for crossings. The preceding
forward prefix costs O((1+z) f(m')) by (6). Summing over m' costs

    Σ_{0≤m'≤λ(r−b)} (2p)^z (1+z) f(m') ≪ f(r−b)

by splitting at half the upper limit. Summing over b now costs
O(f(r))=O(f(N)). The strip sum converges since 4p>1. This proves (7).

## 4. Forcing a smaller visitor while keeping the bounds

Work on y ≡ −2 mod 3^K. Every inverse word stopped at odd K is
legal at −2. At this negative root its endpoint is −s for a positive
odd integer s. In absolute values these paths reverse the mirror map
with odd step (3s−1)/2. No state repeats, since 2 goes to 1 and stays
there. Distinct stopped words give distinct s by forward determinism.
For every prefix with i≤K odds and absolute endpoint a, its gain g
satisfies

    g = (2/a) ∏ (1−1/(3u))^(−1) ≤ 2(K+1)/a,

where u ranges over the distinct odd inputs of the forward mirror
segment. In increasing order the l-th input is at least l, and
3l/(3l−1) ≤ (l+1)/l. Therefore all C through K odds are O((K+1)²)
and, for each fixed σ>1, the stopped gains satisfy

    Σ g^σ ≪_σ (K+1)^σ.                                        (8)

Fix a shortest path through odd K. Its varying endpoint v is a
Haar coordinate on our root class. Every other stopped endpoint
w is an affine function of v as in (7), since the ratio of the
two gains is a power of two and both endpoints are integral at −2.

Use the bridges of §3 at v. For every stopped path of gain g,
apply (7) at its endpoint with A=log₂(P/g), where P=(K+1)^6.
The excluded probability summed over all paths is o(f(N)) as
K grows, uniformly in N. Indeed −log₂ p>1, so for fixed
1<σ<−log₂ p the factor (1+A)^c p^A is O((g/P)^σ), and (8) applies.
Consequently a mass ≫ f(N) in bridge probability remains. On the
corresponding y classes every inverse path through K+r odds has
gain and C at most

    D₀ = C₃ (K+1)^6

for an absolute C₃. This follows by splitting at odd K and using
the composition law C_total=C_first+g_first C_second. The margin
between polynomial and exponential growth in K is important here.

## 5. Selecting the exact length

For each remaining root class through K+r set e_b=n_b−b. Define

    B_b = 3^(N−e_b) / 2^N.

This is the gain from extending a shortest path to length N by
all O when n_b≤N. As a numerical sequence it is nonincreasing,
and by (3) drops by a factor at most 27 per step. Fix K so large
that §4 applies and W=(3/2)^(K/2) exceeds 100 D₀. Take N large
relative to K. At b=0 we have B_0>27W. At b=K+r,

    n_b ≥ λb−log₂ D₀ > N,    B_b ≤ D₀

by the gain bound. At the first b with B_b≤27W we therefore
have W<B_b≤27W, n_b<N, and 27W<2(3/2)^K by enlarging K.

We need m=N−n_b bounded independently of N. We may discard bridges
whose first J bits have fewer than pJ/2 even letters, with J a
sufficiently large fixed integer depending on K. This costs
O((J+1)exp(−c'J) f(N)) for N≥2J by a binomial deviation bound
on those bits and (6) on the rest. Set b'=K+r−J. A path through
b' odds is given by the fixed shortest path through K followed
by the reversed bridge through r−J odds. This omits at least the
first J forward bits (the omitted part contains J odds). Hence

    e_(b') ≤ 3K + N−r − pJ/2.

Then log₂ B_(b') ≥ λ(pJ/2−3K), which exceeds log₂(27W) for J
large. So b>b', n_b≥λb−log₂ D₀ and m=O_K(1).

All retained bridges have the same individual bit probability
≍2^(−hN). Their terminal classes have bounded multiplicity, so the
root mass obtained is ≫ 3^(−K−r) 2^(hN) f(N) ≫_K F(N).
Replace each class by the containing class mod 3^b at the selected
cut. These larger classes are equal or disjoint, since first crossing
is decided by those digits. All required bounds through b persist,
and b>K. Section 2 now costs only a fixed factor on each such class.
This proves the target construction.

## 6. Passage to ordinary integers

For clarity, the following cutoff argument handles the complete visitor
orbit. Let u(q) be the least positive source ever reaching q. Among
q≤Y the upper limiting fraction for which the first visit by u(q)
takes more than J steps tends to zero as J tends to infinity.

Indeed fix M large and η=2^(−0.1M). Except for an upper limiting
fraction exponentially small in M, q≤Y has T^M(q)<ηY. This follows
from the binomial parity count on complete blocks mod 2^M, since
λ/2−1<−0.1 and the affine offsets are bounded for fixed M.
For each such q mark the last state ≤ηY on its minimum-source path
through q, if one exists. Each possible mark accounts for at most
M+1 such q. From the mark until the next visit ≤ηY, the first
such target forces a return within M steps. If the mark itself is
the target this adds at most one. This costs at most (M+1)ηY.

Otherwise u(q)>ηY. A source taking longer than J never drops below
itself through J, since every intermediate state reaches q. Such
sources ≤Y have upper limiting fraction exponentially small in J
by the binomial bound again (at fixed J, a slope below one allows
only boundedly many exceptions). Each accounts for at most M+1
of the remaining targets, since after the first such target the
orbit drops below ηY within M steps. First let J grow and then M.
This proves the cutoff.

For fixed i, H(x)>i exactly when u(T^i x)=x. Truncating the inverse
search at J≥i gives a periodic test up to finitely many exceptions,
since on finitely many residue classes it compares finitely many
affine functions. It also permits any fixed finite descent test.
The cutoff removes a vanishing upper density of starts since
T^i x=O_i(X) for x≤X and each target has at most 2^i preimages.
Thus the densities in (1) exist.

Now take J≥N. The finite event that a unique maximizer through J
has length N, gain in (W,27W], and y ≡ −2 mod 3^K has mass
≫ F(N) by §§1–5, uniformly in J. Among y≤X impose even parity
at cost 1/2 by CRT. For fixed J and sufficiently large y on each
class, that word gives the unique minimum through J by its strictly
largest gain and (2). Outside the cutoff error, its source x is
u(y). We have x≤X and H(x)>N. The targets map injectively to x
since T^N x=y. Also y/2>x, whereas K odd inverses from y/2 give
a positive source at most y/(2(3/2)^K)<x for sufficiently large y.
Thus H(x)=N+1<D(x). Let X tend to infinity and then J to infinity.
This proves the lower bound.

For the upper bound H>N requires no descent through N. At fixed N
only words with every nonempty prefix of positive displacement
contribute to density. Such words ending at displacement z≥0
have individual Bernoulli-α probability
2^(−hN)(α/p)^(z/λ). Apply (6) and sum over endpoints to get
O(2^(hN) f(N)) words. Each has natural density 2^(−N), by the
parity-residue bijection (equal parity steps reduce the valuation
of a difference by one). This proves (1).

## Finite cross-checks

As a check on (3), enumerating stopped inverse words by increasing
length for all 1458 unit residues modulo 3^7 and b=1,...,7 gave all
four increments and no others. For the 18 units represented in
[1,26] and b=1,2,3 I chose a shortest word (lexicographically least
successive gaps), D₀=(3/2)^b and the least m satisfying (4).
Enumerating stopped words at y₀ through length N+5 gave 300 cases
in total. Their j were nonnegative, the l were odd integers satisfying
(5), and l=1 for j<2. These are small exact-arithmetic checks only.

## Limits and controls

The mirror calculation at −2 is inside the normalized inverse tree.
For the mirror and +5 controls one can still use the same normalized
root y/b in the ternary integers, with translation b equal to −1 or 5.
This is a measure-preserving change, so the estimate at normalized
−2 is unchanged. For example the physical +5 odd inverse at 2 gives
−1, but for any fixed finite cutoff all legal paths lift positively
at sufficiently large physical targets. Their endpoints are
(y−bC)/g, with unchanged leading slopes. The K-step visitor estimate
likewise changes by a bounded additive term at fixed K. The cutoff
and fixed-clock upper bound use only these slopes and the parity
bijection. Thus (1) also holds for the two controls.

A cycle or escape in a component with least member x>1 would give
H(x)=∞ at that member. The atom estimate controls fixed clocks in
density and cannot rule out even one such exceptional integer.
