# The first repeated parity block across rises and falls

**Paper theorem, ineffective.** On an escaping positive integer orbit
of shortcut Collatz let r(k) be the shortest prefix length containing
two equal k-bit parity blocks at distinct starts, allowing overlap. Then

    limsup r(k)/k ≥ 13/2.                                           (1)

Thus for every c < 11/2 there are arbitrarily large k for which the
first floor(c k) starts all give different k-bit words. This improves
the unrestricted 5.419… ratio in [PR 175](https://github.com/AnarchoSystems/Collatz/pull/175).
Its stronger positive-lower-growth result addresses a separate case.
Here even a return to very low log height is allowed between the two
occurrences. There is no assumption of a limiting odd frequency.

The main point is to keep a single count of repeated positions, even
across returns, but apply the arithmetic estimate only **inside** one
excursion at a time. This gives a bound on the duration of every
excursion relative to its starting time. The bound lowers the maximum
possible growth rate, so it can be used again.

The proof uses the paper estimate of
[distinct corrections](../Shared/DistinctCorrections.md). Section 5
gives the argument needed here, including its flagged small-sum step.
No Lean certificate is claimed.

## 1. Scaling the log heights and matching intervals

Logs are binary. Let λ=log 3, β=λ−1 and c=2/11. Suppose the limsup
in (1) is strictly smaller than 13/2. For every fixed u>0 and large
integer scale n there is a repeat of length floor(c u n) with second
start strictly before u n by a positive multiple of n. This uses
r(k)−k for the second start.

Use dates starting at zero. Pass to a subsequence on which the
linearly interpolated log heights log(x_i)/n at times i/n converge
uniformly on compact sets to h. We have h(0)=0, h≥0 and slopes
between −1 and β in the sense of secants: the step increments are
−1 or β+o(1) by escape. We also pass to limits of the closed sets
of scaled triples of first start, second start and matching length,
including all shorter matches. One precise construction takes Hausdorff
limits in each integer box [0,M]^3, diagonally, including zero-length
triples, then uses their union. Every retained triple is approximated
along the same subsequence, so any finite list can be used together.

Write i,j,l for the entries of a limit triple. The parity congruence
implies

    l ≤ max(h(i),h(j)).                                            (2)

Indeed the two distinct integer states differ by a nonzero multiple
of two to the matching length, since each common step removes one
power of two. This survives even if i=j in the limit. In particular

    max_{0≤v≤u} h(v) ≥ c u                                         (3)

for every u>0 by compactness of the repeats just obtained.

Mark the union of the open intervals (j,j+l) of all triples, and
let S(u) be the length marked below u. Thus S is nondecreasing and
1-Lipschitz. At any **unmarked** u>0 the strict slack in the second
start gives a triple of length c u with

    j ≤ (1−c)u,     S(j+c u) = S(j)+c u.                           (4)

In fact the second start is strictly before u, so its open interval
cannot extend across u. Endpoints cost no length.

## 2. A budget in one excursion

For a component (s,z) of {h>0}, possibly unbounded on the right,

    λ S(t) ≤ β t + s              (0 ≤ t ≤ z, t finite).          (5)

For t≤s this follows from S(t)≤t. Fix s<t<z. Approximate S(t) from
below by finitely many of the open intervals, clipped to [0,t].
This is possible by inner regularity and a finite subcover. Realize
these repeats at scale n. Truncate at floor(t n) and trim overlaps
to get boundedly many disjoint target pieces with their earlier
sources. The omitted length relative to n can be arbitrarily small.

Here are details when the lag d in integer steps is tiny. Replace d
by its least multiple v≥ρ n, ρ>0 small, dropping at most v−d<ρ n
initial letters of that target. The remaining letters agree with their
translate by −v by chaining the original equality within the target.
Cut into chunks of length ≤v, so every source ends by its target start.
The number of chunks is bounded for fixed ρ and the fixed finite list.
Tracing each copy back through earlier chunks terminates at uncovered
letters, with only boundedly many cuts since the chunk index strictly
decreases. Split the uncovered intervals at all resulting endpoints.

Consequently [0,floor(t n)) is tiled by atoms or copies of atoms
whose total original length is at most (t−S(t)+δ)n for any fixed
δ>0 and all large scales. First choose the list and then ρ.
To use the arithmetic estimate only on [floor(v n),floor(t n))
for s<v<t, also refine the affected atom at the cut and propagate
that split through its copies. The number of pieces stays bounded.
The log heights in this smaller interval have a positive linear
floor by compactness. By §5 each distinct tile costs at most λ
times its length, even if its original lies outside the interval.
Hence

    t−v ≤ h(v) + λ(t−S(t)+δ).

Send δ to zero and v down to s. Since h(s)=0 this gives (5),
with continuity handling a finite right endpoint. No estimate was
applied across a low cut.

## 3. Zeros and growth

First, s=0 is impossible. Otherwise restrict to 0<t<z and put
a=inf S(t)/t there. The infimum can be approached on unmarked
dates: on each marked component S(t)/t is nondecreasing, and a
marked interval starting at zero would violate (5). By (2),(4),
j≥cu/β and S(u)≥a j+c u at an unmarked u, hence
a≥c/(1−c/β)>1/4. Now (5) at j+cu requires

    c u ≤ (β−λ/4) j ≤ (β−λ/4)(1−c)u < c u.

So all nonempty excursions start at a positive zero. By (3) at
least one excursion exists.

Suppose globally h(v)≤d v, initially d=117/200>β. Fix any
excursion and divide all times, heights and lengths by s, so it
now starts at 1. The preceding formulas scale unchanged with s=1.
Before time 1, h(v)≤min(d v,1−v), of maximum d/(1+d).
After 1, h(v)≤β(v−1). Thus in (4) we have the two lower bounds

    j ≥ c u/d,
    j ≥ 1+c u/β                  if c u > d/(1+d).               (6)

If these tests and (5) force z/s < L in the original coordinates
for every excursion, then the global slope bound improves to

    h(v) ≤ d' v,      d' = (117/200)(L−1)/(L+117/200).           (7)

Indeed in each excursion h(v)≤min((117/200)(v−s),Ls−v),
and the ratio to v is largest where these lines meet.

## 4. Integer certificate for ten applications of (7)

Use D=500. For the rescaled excursion starting at 1, entries b_i
are lower bounds on 11 D S(i/D) while i/D is in range. Start with
b_0=0. If the grid cell from (i−1)/D to i/D is entirely marked,
add 11. Otherwise an unmarked u in it gives (4), with 11 D c u
at least w=2(i−1). For m=floor(D j) this yields b_m+w as a lower
bound. The candidate m must satisfy (6), the upper bound in (4)
and, by applying (5) at j+cu,

    λ b_m + w ≤ 11β(m+1)+11D.

All relaxations below use 15849/10000 < λ < 15850/10000, checked
by 2^15849 < 3^10000 < 2^15850. Thus the following integer recurrence
only drops impossible candidates. The first failing grid point gives
L=i/D since (5) cannot hold there. Start d=P/Q=117/200.

    b[0] = 0
    for i = 1,...,5000:
        w = 2(i−1)
        b[i] = b[i−1]+11
        for m = 0,...,i−1:
            skip if 11m > 9i
            skip if 11P(m+1) ≤ Qw
            skip if w(P+Q) > 11DP and 1287(m+1−D) ≤ 200w
            skip if 15849 b[m] + 10000w > 64350(m+1) + 110000D
            b[i] = min(b[i], b[m]+w)
        if 15849 b[i] > 64350i + 110000D:
            record i and b[i]
            P = 117(i−D)
            Q = 200i + 117D
            end this round

The cell at i=1 may use u=0, for which the zero bound is valid.
Two integer evaluations agreed on the failing indices. One enumerated
the candidates as displayed. The other advanced the lower bound on m
monotonically, since the lower tests only grow stricter as i increases
and the b entries are nondecreasing (also checked during enumeration).

| round | i | b[i] |
|---:|---:|---:|
|1|3691|18462|
|2|2892|15216|
|3|2572|13915|
|4|2382|13146|
|5|2247|12597|
|6|2142|12171|
|7|2041|11762|
|8|1938|11344|
|9|1816|10850|
|10|1692|10345|

Now d=139464/396900 and d/(1+d)<0.261. At **any** positive zero
rescaled to 1, the maximum h through u=1.45 is at most
max(0.261,0.585·0.45)=0.26325, strictly less than c·1.45.
This contradicts (3) and proves (1).

## 5. Arithmetic justification of the tile cost

For clarity here is the required case of the
[translated-monomial proof](translates-and-defects.md), based on
[Weaver, paper 173](https://rstation.ai/problems/collatz/papers/173).
On a window of length L=O(n) with log heights between ηn and Cn,
η>0 fixed, split into boundedly many tiles. We need

    L ≤ log x + λ Σ_{distinct tiles w} length(w) + o(n),          (8)

where x starts the window. A tile of length l and odd count a has
2^l y_end = 3^a y_start + c(w) with 0≤c(w)≤3^l−2^l. Normalizing
by the accumulated slope yields

    Z = 2^L y_final / 3^total_odds = x + Σ_j μ_j R_j,

where zero terms are omitted, R_j is c(w_j) stripped of 2 and 3,
and μ_j is a positive rational {2,3}-unit of log height O(n).
The sum of terms is ≤ x 2^(−ηn/2) for large n by multiplying
the step corrections 1+1/(3y). Also v₂(Z)≥L.

If (8) fails by a fixed positive multiple of n, stabilize the number
of terms and the equality pattern of the R_j along a subsequence.
Diagonalize all rational polynomial zero tests in the finitely many
sequences so each holds eventually or fails eventually. Use rational
linear algebra on sequences modulo eventual equality. The group
generated by the μ_j modulo constants is finitely generated and
torsion-free by positivity. Lift a basis γ, writing μ_j=q_j γ^a_j
in multi-index notation with fixed positive rational q_j.

**Small sums.** For fixed distinct shifts s and fixed rational
coefficients b_s not all zero,

    |Σ b_s γ^s| ≥ 2^(−o(n)) max_{b_s≠0}|γ^s|.

No ratio of distinct monomials can be constant infinitely often,
by stabilization and the basis choice. A recurring zero sum would
give a fixed minimal vanishing subsum on a subsequence. Divide by one
term and apply [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604)
to the resulting nondegenerate equation in rational {2,3}-units.
Finitely many ratio tuples are possible, a contradiction. For an
exponentially small nonzero sum use the coordinates γ^s with b_s
nonzero. At infinity replace a largest coordinate by the sum,
fixing its index on a subsequence. Keep coordinates at 2 and 3.
The product of absolute values over the three places equals the
absolute sum divided by that largest monomial. The
[p-adic Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
gives a recurring dependence, already excluded. Indeed the height
is at most exponential and scaling these S-integers to primitive
integers cannot increase the product. One term is immediate.

**Common basis.** Take a large fixed integer box I of shifts and
a box E containing I and all I+a_j with |E|/|I| arbitrarily close
to one. In rank zero both are singletons. Write m=|I| and take
lists X_s=γ^s x and Z_s=γ^s Z for s in I. The shared list G has
one entry γ^e R per distinct R and e in E. The spans (X,G) and
(Z,G) coincide, say of dimension d. Both X and Z have rank m.
For any partition G=A∪B into disjoint labels the spans (X,A)
and (Z,B) share the m vectors obtained from X_s by adding just
the terms of γ^s Σ μ_j R_j with labels in A. They are independent:
in any fixed combination the added terms are exponentially smaller
than the lower bound on the X combination just proved. Thus
rank(A modulo X)+rank(B modulo Z)≥d−m. By
[Edmonds' matroid intersection theorem](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/1-A.3.b.pdf)
some d−m shared entries H complete both lists to bases.

Use the forms (X,H) at infinity and 3 and (Z,H) at 2 on the same
coordinate vector in the first basis. The basis change is fixed
rational by construction. The shifts cancel by the product formula,
so the local product is at most

    (x 2^(−L))^m ∏_{distinct R} R^|E|.

Since Σ log R ≤ λ Σ length(w) over distinct tiles, a sufficiently
large fixed box gives exponential saving. The same Subspace Theorem
then contradicts stabilization and independence of the basis. In
dimension one the product is bounded below directly by the product
formula up to a fixed change of basis. This proves (8).

**Scope.** The proof survives on high positive paths of the mirror
and +5, using absolute corrections multiplied by the fixed translation
magnitude. No sign distinction is obtained. A cycle already repeats
at bounded lag, so (1) is specific to escape. It remains open whether
the first repetition ratio has to become arbitrarily large without
any growth hypothesis.
