# Independence of eventual outcomes at distinct multipliers

**Paper argument conditional on manuscript inputs.** Let T halve
evens and send odd x to (3x+1)/2. For each of a fixed finite list
of distinct positive integers a coprime to 6 take a binary label
b_a of natural density ρ_a satisfying b_a(Tx)=b_a(x) for all
sufficiently large x. For fixed integer shifts c_a, on X ≤ v < 2X,

    (b_a(av+c_a))_a  →  independent Bernoulli(ρ_a) variables.       (1)

The convergence is in law for uniform integers, also after restricting
v to any fixed progression. There is no rate here. In particular with
R the label of reaching 1 and ρ its density,

    #{odd v ∈ [X,2X), 3∤v : R(5v)=R(7v)=1, R(v)=0} / X
           → ρ²(1−ρ)/3.                                           (2)

With the density and positivity inputs below, **o(X) failures on
any unbounded sequence of octaves suffice for Collatz**. This applies
both to a missing cycle basin and to an escaping component. It
strengthens the X^(1/63) lower bound for failures in
[simultaneous descents](simultaneous-descents.md) under additional
analytic inputs. It does not evaluate the count on that note's
sparse minimum filter. For multipliers 3 and 9 the common count
can synchronize and the independence conclusion is inappropriate.

## Inputs and proof strategy

I use [Lean Assurance Lab, rStation 355 v1](https://rstation.ai/problems/collatz/papers/355),
especially the scalar estimate and common calendar of C1356, the
grid replacement and long average of C1357, and the vanishing
fixed-shift disagreement of C1358. For the application I use the
same existence of ρ and positive predecessor densities as C1358
(so 0<ρ<1 if Collatz fails). These are external inputs, not checked
here. No Lean certificate. The single-family estimates below refer
to this manuscript. Its affine disagreement law concerns ratios
that are powers of three. Here the several families have different
multipliers even after allowing powers of two and three.

I give the details of the extension because scalar conditional
normality is insufficient on its own. The main changes are a bound
on time near count equality without absorption, and a joint limit
for the different families under conditioning on the lower level.
The large gap argument adapts the offset count in C1356. The
conditioning argument uses its reverse thresholds, with only one
threshold per family and a fixed partition before taking limits.

Put d=log₂(4/3), r_k=floor(k log_{4/3}3). For U uniform on an interval
in a fixed compact subset of (0,∞) of length bounded below define

    X_l^a(k) = floor(2^(dl) aU 3^k (4/3)^(−r_k)),
    B_l^a(k) = b_a(X_l^a(k)),
    F^a_{l,s}(k) = k + p_{2(l−s)}(X_l^a(k)) − (l−s),

where p counts odd steps. Use m/100 ≤ q=n−m ≤ m/40. Indices in
a window are O(√m) with any fixed implied constant. Let D_s
reveal U through floor(ds+s^0.8/2) fractional binary places and
its integer part. These fields are nested. The scalar estimate
of C1356 for aU holds also given D_s. Indeed its finer cells in
aU determine D_s except within exponentially small total length
of the coarser boundaries, so bounded tests against D_s weights
transfer. Conversely X_s^a(k) is known in D_s up to exponentially
small probability by counting floor boundaries.

The joint estimate needed is that given D_m the scaled increments

    (F^a_{n,m}(k_a)−k_a)/√m                                       (3)

have independent centered normal limits of variance q/(2m), in
mean conditional error on rectangles. As usual pass to subsequences
with the time ratios and scaled starting positions convergent.

## 1. Common bits and the absence of locking

Use the calendar of C1356. A start at level l and index k enters
at decreasing date D₀=2(l−r_k), with unrounded value
a 2^D₀ 3^(k−D₀/2) U. Its position after j steps is k+p_j−j/2.
At a common date D the unrounded multiplicative expression is
a 2^D 3^(position−D/2) U. For any fixed list in this window let
D* be the largest entry date and e* the least entry exponent k−D₀/2.
Use V=2^D* 3^e* U. The coefficient is ≥2^(dm), by the start
attaining e*. Each initial integer is floor(a 3^e V / 2^b)
with e≥0 and b=D*−D₀. Expose the fractional part of V and the
integer bits from the bottom. Through 2q+O(√m) bits the integer
can be replaced by Haar bits at exponentially small cost by full
periods. Every active state has odd coefficient on the unread
quotient. Each position increment is a predictable sign times
the same fresh fair sign divided by two.

Take two different multipliers A,B with positions separated by h≥0,
the higher state Y on arm A and lower state Z on arm B. Then

    B Y − A 3^h Z = u

is an integer fixed by the exposed data. The signed position gap
is a martingale with moves 0, ±1. The decision to move is predictable
and on a move the direction is fair. During a hold of length L the
states have the same L parities, hence Y ≡ Z mod 2^L. Conversely
equal low bits give matching parities by the parity bijection.
Conditionally the chance of this hold is at most

    min(1, 2^(v₂(B−A3^h)−L)).

In fact the congruence fixes (B−A3^h)Z modulo 2^L and Z is Haar.
The coefficient cannot vanish, and its valuation is O(1+h).
Thus the expected waiting time to the next move is O(1+h),
including at zero. Up to O(m) moves a simple symmetric walk
visits each site O(√m) times in expectation, uniformly in its
initial state by the binomial bound. Apply the waiting estimate at
each arrival, including the initial one, truncating at the end of
the overlap. For H≥1 the expected time at absolute gap ≤ H is

    O((H+1)² √m).                                                  (4)

The walk can be continued with fresh signs after the experiment.
No assumption of independent holding times is needed.

## 2. Vanishing cross variation

On an overlap of order m discard the first m^(3/4) dates.
Except with probability o(1), from then on p_Y ≥ h, where p_Y
counts odd moves since the higher arm entered. Indeed positions
are O(m^(2/3)) by fair walk tails and both counts exceed m^(3/4)/4.
Also throughout the window the forward gains and additive offsets
are ≤ m^6 with probability 1−o(1). Their expectations are 1 and
O(m) at each date, by the independent marginal parity bits. Thus
on these past bounds

    |u| ≤ C m^6 3^h,       u ≡ B 2^(−j) C_Y mod 3^h,

where j is elapsed time on Y and 2^j Y=3^p_Y Y_start + C_Y.
The real bound follows by cancellation of the unrounded expressions,
allowing for the two propagated floor errors. The modular bound uses
p_Y ≥ h. For each orientation, h,u and p_Y this leaves at most
1 + m^6 2^j / 3^h possible numerators C_Y, since B is a unit at 3.
At fixed count each determines the parity word by reduction mod
2^j and the parity bijection. Each word has probability 2^(−j).
Since 3^h ≤ 2^j on these bounds for large m, the probability of
a specified h,u and orientation on the bounds is O(m^7 3^(−h)).

Partition into blocks of length L=ceil((log₂ m)^4). By (4) and
Markov, blocks starting at h≤4L occupy o_P(m) dates even charging
a whole block per such date. At larger h the next L-bit state
residues of Z,Y fix u mod 2^L. For fixed h and orientation at
most O(m^6 3^h / 2^L) offsets qualify. Given the past the lower
residue is uniform. Consequently at a given block and h the mass
of each specified pair of future parity words on the past bounds
is O(m^13 2^(−2L)). Only past restrictions are used here.
Under independent fair words the sum of products of parity signs
has absolute value > L^(3/4) with probability ≤ 2 exp(−√L/2).
A union bound over the polynomially many gaps and blocks therefore
suffices. This proves that the sum of sign products is o_P(m).

In particular, on any fixed finite partition of [m,n] into
macroscopic subintervals, choose **one deterministic start per
multiplier per subinterval**, run from its upper level to its lower
level. All the scaled increments converge jointly to independent
centered normals with variance equal to half the respective level
length divided by m. Indeed apply the bounded-increment martingale
central limit theorem to linear combinations. Diagonal variations
are deterministic, distinct arms on the same interval have the
cross bound just proved, and different intervals overlap in at
most O(√m) dates from calendar shifts. This assertion makes no
independence claim for two positions on the same arm in one interval.

## 3. Conditioning by reverse thresholds

Test (3) against an arbitrary real D_m weight W_m with |W_m|≤1.
Take a fixed K and levels s_j=m+floor(jq/K), 0≤j≤K. Pass to a
joint subsequential limit of the weight, the required full paths
observed at the levels, and the one-interval maps on all rational
scaled positions (multiply positions by √m and round down for
input, divide outputs by √m). Denote the limit maps from j to j−1
by f_j^a and the limiting weight by W.

Here are the order and scalar facts used in this limit.

* For each a the maps are nondecreasing on the rationals. A through
  path with position x at j and y at j−1 satisfies y≤f_j^a(v)
  if x<v, and y≥f_j^a(v) if x>v. This is the single-family
  calendar comparison of C1356 applied to aU. On fixed lists the
  O(√m) date differences cost o_P(√m) position. To reverse order
  the paths must tie, whereupon the single-family fusion estimate
  gives only o_P(√m) overshoot. Countable lists follow by intersection.
* Each f_j^a(v) separately is normal about v with variance
  σ²=lim q/(2Km), even given W and all maps on intervals below j.
  Indeed the lower starts are measurable to vanishing error at
  D_{s_{j−1}}, and the scalar estimate there applies since K is
  fixed and s_j−s_{j−1} ≥ s_{j−1}^0.97 eventually. Test finite
  lists then use a monotone class. This statement concerns a single
  evaluation at a time.

Start a reverse threshold R₀^a at a deterministic final cut for each
arm. Recursively let R_j^a be the supremum of rational v with
f_j^a(v)<R_{j−1}^a. These thresholds are finite by Gaussian tails.
There is almost surely no equality at any rational test by the
second fact. In particular each reverse increment Δ_j^a is N(0,σ²)
given W and all earlier maps, by testing thresholds at rational v.
Thus for a deterministic initial position the forward endpoint is
below the cut iff the initial position lies below R_K^a, almost
surely. Indeed strict inequality propagates down by inserting a
rational strictly between the two positions at each step. The
opposite strict inequality propagates likewise. Initial equality
has probability zero by the scalar reverse walk.

**Without W**, all reverse increments are jointly independent.
For deterministic target vectors at the K steps the corresponding
inverse evaluations have product Gaussian laws by §2. Testing each
against a rational cut uses just one forward evaluation per arm
and interval, with equality events null (the inverse has continuous
marginals). For adaptive targets round each preceding reverse
position down to a fixed mesh before inversion. The probability of
any prescribed itinerary of mesh cells factors by the deterministic
target statement, since on that itinerary the targets are specified.
This gives the rounded Gaussian recursion. Send the mesh to zero
at fixed K. Indeed each inverse is almost surely continuous at its
actual incoming threshold, by absence of equality at rational
positions and monotonicity. The recursion thus converges almost
surely, and the rounded Gaussian recursion converges to independent
Gaussian walks.

To retain W take any fixed real test vector t. Put S_j=t·R_j
and V=Kσ² |t|². Compare E[W exp(iS_K)] with
E[W exp(iS₀)] exp(−V/2) by telescoping
exp(iS_j − (K−j)V/(2K)). Taylor expansion through order two
costs O_t(K^(−1/2)) in total by scalar third moments. Linear
terms vanish and diagonal terms cancel to this accuracy by the
scalar conditional laws. The remaining terms are constant multiples
of sums over j of

    E[W exp(iS_{j−1} − (K−j)V/(2K)) Δ_j^a Δ_j^b],    a≠b.

Freeze the exponential at the start of groups of ceil(√K) steps.
The total error is O_t(K^(−1/4)) by Cauchy–Schwarz, since the
L² change in the exponential is O_t(K^(−1/4)) and each product
has L² norm O(1/K). In each group the unweighted sum of products
has L² norm O(K^(1/4)/K) by unconditional independence, so all
frozen terms together are O(K^(−1/4)). The independent Gaussian
comparison thus holds in the limit K→∞. Formally one may first
fix the subsequential weighted forward rectangle probabilities
and then extract for each K. The reverse terminal laws are tight
and have continuous Gaussian marginals, so characteristic function
comparison transfers to orthants (split nonnegative weights first).
This proves (3) by taking the sign of the conditional error as weight.

## 4. Passing to permanent labels

For each family separately apply the grid replacement C1357 (4)
to aU. In a bounded range of scaled increments, replace the label
at n by B_m^a at the left endpoint of the cell containing the
incoming position at m. With range [−R,R] and mesh 1/R the
limsup error is O(1/R). The finite grid labels are known to
vanishing error given D_m. Hence (3) makes the probability that
all labels are one equal, up to o(1), to

    E ∏_a (P_q B_m^a)(k_a),

where P_q adds a floored centered normal of variance q/2 to the
index. To pass from the fixed grid to P_q use C1357 (3), bounding
the mean label difference inside a cell by O(1/R+1/√m), then
let R increase. This is uniform for k_a=O(√m) by subsequences.

Start with indices zero. Iterate a fixed J times with the next
level floor(50/51 times the current one). The independent Gaussian
indices are O_P(√n), so fixed large truncations justify each
application, since J is fixed. At level l after J steps the total
index displacement on each arm can be replaced by a single floored
normal of variance (n−l)/2, at mean label cost O(J/√l) by C1357 (3).
Now n→∞ followed by J→∞ makes these averages tend in L² to ρ_a
by C1357 (1). Indeed the normal weights are mixtures of uniforms
on centered integer intervals by unimodality, with mixture mass
on lengths ≤ C√l at most O((1+C√l)/√(n−l)). The long-average
estimate applies uniformly as C increases. Boundedness gives the
product limit. Complements give all patterns.

Finally let U=2^(−dn) times a uniform real in [X,2X), with
n=floor(log₂ X/d). Replacing floor(a times this real) by av+c_a
for v its floor costs o(1) by fixed-shift disagreement on the
ambient octave and bounded multiplicity. Likewise shifting v by
one changes the pattern on o(X) integers, so fixed residue classes
have equal limiting frequencies. This proves (1) and (2).

## 5. Multiplicative tests

A consequence of (1) is uniform decorrelation from bounded
multiplicative functions. Let f(v) be any pattern indicator in (1)
minus its product probability. Then

    sup_g |Σ_{v≤X} f(v) g(v)| = o(X)

over complex multiplicative g bounded by one, including Liouville
and Möbius. Here is the short Kátai argument. For distinct fixed
primes p,q larger than 3 and all a, the two lists pa and qa have
no common member. Thus Σ_{v≤Y} f(pv) f(qv)=o(Y) by (1) and dyadic
summation. Choose a fixed finite set P of such primes with
H=Σ_{p∈P} 1/p large. The number of distinct prime divisors from P
has mean H+o(1) and variance ≤ H+o(1) by residue counting.
Multiply the tested sum by H and replace H inside by this count
at cost ≤ X√H+o(X). Expanding it and replacing g(pv) by g(p)g(v)
costs O(X Σ_p 1/p²)=O(X). What remains is bounded by

    √X (Σ_{v≤X} |Σ_{p∈P, pv≤X} g(p) f(pv)|²)^(1/2)
          ≤ X √(H+o(1))

by the pair estimate for each off-diagonal term. Let H increase.
In particular, under these inputs a nonvanishing correlation of
the reach-one label with any mean-zero bounded multiplicative
function is impossible even if Collatz fails.

**Scope and checks.** As a finite check on §1, for v uniform modulo
2^19 the correlations of the 19-step odd counts for (v,5v),
(v,7v), (5v,7v) were respectively 575200, 1901764, 139956 divided
by 19·2^19 (enumeration of all residues). The correlations are
still visible. This does not test the permanent limit. The hold
and offset arguments tolerate the mirror and +5 translations
(with offset counts changed by a fixed unit factor at 3). The
external permanent-label inputs are used only for +1. Even here
the law allows nonconstant eventually invariant labels, such as
visiting a fixed transient target. A contradiction for Collatz
would require exploiting more than this large-input invariance.
