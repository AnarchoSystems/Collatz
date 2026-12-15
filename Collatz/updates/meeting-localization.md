# First meetings through any fixed delay beyond the binary clock

**Paper proof.** T is the shortcut map (odd step (3x+1)/2). Let H(x)
be the first i≥0 at which T^i x is visited by a smaller positive
start, at any time. Let D(x) be first strict descent. Missing times
are infinite. Put

    α = log₃ 2,    θ = H₂(α),    ρ = 2^(θ−1),
    F(t) = ρ^t (t+1)^(−3/2),    d_t = dens{H>t}.

Here H₂ is binary entropy, dens is natural density. For each fixed
real C, as t→∞ uniformly for X≥2^(t−C),

    #{x≤X : H(x)>t} / X = d_t + o_C(F(t)).                         (1)

The same absolute error holds with H=t or H=t<D and the corresponding
densities. On H>t one can additionally filter by any fixed number
of initial and final parities, the next parity, the total odd count
through t, and any fixed odd source modulus. The filter can vary with t.

This crosses the boundary t=floor(log₂ X) of the relative
first-meeting estimate in [Weaver 178](https://rstation.ai/problems/collatz/papers/178)
and [PR 212](https://github.com/AnarchoSystems/Collatz/pull/212).
With Theorem 1 of Weaver 178, d_t ≫ F(t), so (1) is relative.
With the [meeting atoms](meeting-atoms.md) lower bound the two
exact-clock versions are relative too. Those lower bounds are
separate manuscript inputs. Neither is used in the absolute error.

The issue with applying [Weaver and Wren 87](https://rstation.ai/problems/collatz/papers/87)
directly is that a meeting test can read the entire parity word,
including the arrangements inside their interchangeable blocks.
The main step below localizes the visitor test to the **two ends**
of a surviving path. With critical tilted bits a rival's count
loses ground at mixed steps. A long first synchronization therefore
requires long stretches of matching parities, which are also rare.
The uniform argument has to sum over all possible alignments.

## 1. Excursion bounds and the visitor deadline

Write A_i for odd count through i, S_i=A_i−αi and g_i=3^S_i.
An excursion of length t means S_i>0 for 1≤i≤t. Fair parity on
a complete binary period is exact, since adding 2^i toggles the
next parity after i unchanged steps. On x>√X and clocks ≤t+O(1),
D>t is equivalent to an excursion. Indeed on a non-descending
segment the correction to the gain is a product of 1+1/(3v)
over odd inputs v, hence 1+O(t/√X). Nonunit gains here differ
from one by at least an inverse power of t by the fixed-base
[Baker–Wüstholz bound](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2).
A nonempty gain cannot equal one. Small x cost o(X F(t)).

Under independent Bernoulli(α) bits, a walk starting at height
u≥0, staying nonnegative for j steps and ending in [v,v+1), v≥0,
has probability at most

    O((1+u)(1+v) f(j)),       f(j)=(1+j)^(−3/2).                   (2)

Use the first and reversed last thirds for survival and a binomial
point bound in the middle. For either sign of the increments,
survival costs O((1+u)/√j): stop at exit from [0,√j], bounding
upper exit by the mean martingale and mean exit time by the
square martingale with bounded overshoots, then use Markov.
For the reversed last third start at v+1. The fair-to-tilted
likelihood is ρ^t ((1−α)/α)^S_t. Hence fair excursion mass is
O(F(t)), also with any fixed relaxation of the floor. Excursions
ending above a large fixed B cost o_B(1) F(t), where o_B(1) tends
to zero as B→∞. For exceptional sets of parity words the actual
fraction is at most (1+2^C) times fair mass, by counting lifts.

Fix a positive integer M and put J=t+M. Call x protected if no
smaller start reaches T^t x within J steps. This implies D>t since
any lower intermediate value gives such a visitor. The difference
between protection and H>t costs, in limsup after division by X,

    O((M+1) F(J)),                                                (3)

meaning the limsup of the ratio is bounded by an absolute constant
for each fixed M,C. Indeed the clock-span lemma of PR 212 applies
with J in place of k. Set aside starts which stay ≥ half their
initial value through J. Otherwise take a late visitor's last w<x.
All subsequent states through arrival are ≥x, so 2w≥x and w itself
survives the half test through J. For fixed w each arrival time
gives at most one protected x. Within M further steps w's orbit
drops below x/2≤w, so all these arrival times lie in a span <M.

For the required O(X F(J)) half-test bound one must avoid a lift
loss exponential in M. Outside x≤√X survival at half forces
g_i>4/9 for i≤J by the product estimate. Prepend two ones to
each word to form an excursion of length J+2. Its source residue
z mod 2^(J+2) has T² z=(9z+5)/4 congruent to x mod 2^J.
On this prefix the map of residues is bijective. The fixed-frequency
equidistribution in §2 applied to z (keeping the prefix) makes
(9z+5)/2^(J+2) modulo one uniform up to o(F(J)) in unnormalized
excursion mass. Thus all full periods and the remaining interval
give O(X F(J)) in the stated limsup, since 2^J/X≤2^(M+C)
is fixed in this limit.

## 2. Source transfer used here

For excursions the joint fair mass of any filter on the first and
last boundedly many bits and total count transfers to [1,X] with
error o_C(F(t)), even with a next bit and a fixed odd modulus Q
(the reference law gives independent uniform residues and next bit).
Here and below the bounded window sizes are fixed before t grows.

For clarity this is the qualitative four-bit argument of paper 87
§§4–6.1 and 7.2, with a modular unit in the character. Take words
of length N=t+1 with last bit free, and binary source residue R.
For each fixed source class c mod Q, parameterize x=c+Qz. The
residue of z is Q^(−1)(R−c) mod 2^N. It suffices to show uniform
interval discrepancy o(F(t)) in fair mass for this residue divided
by 2^N under the filter. Indeed the count of z uses full periods
and one residual interval, with 2^N/X bounded. By Fourier approximation
and the mass bound it suffices to treat each fixed nonzero frequency
2^(N−m)b with b odd (so N−m fixed).

Split into aligned four-bit blocks away from the bounded ends.
Either 1101 or 1110 is allowed from any nonnegative height and
they give the same total count. Each has conditional probability
≥1/128 under uniform excursion words given the past. In log₂ gain
units the all-ones block ends log₂ 3 higher than these blocks.
Three prepended ones more than cover this difference, so the
number of continuations from the higher level is ≤8 times that
from the lower (compare lengths differing by three). There are
at most 16 blocks. With preceding count A at position 4i, exchanging
the pair changes the character phase up to sign by

    Q^(−1) v_i,      v_i = b 3^(−A−3) / 2^(m−4i−2) mod 1,

with odd units inverted at the indicated binary precision. This
follows by composing inverse letters 2y and (2y−1)/3. Condition
on the record identifying only that pair in each available block.
The choices are independent fair bits and the filter is unchanged.
The absolute conditional coefficient is bounded by the product
of |cos(π Q^(−1) v_i)| over the pair occurrences.

Uniformly on admissible paths, the number of vertices with
||v_i||>1/98 tends to infinity. Here || || denotes distance to an
integer. Recall the proof. Put d_i=m−4i−2 and stop at s with
1≤d_s≤4. For centered odd numerators r_i of v_i and counts k_i
in each block, 3^k_i r_{i+1}−r_i=z_i 2^d_{i+1}, |z_i|≤48.
If both endpoints have norm ≤1/98 then z_i=0. Thus boundedly
many large vertices would give boundedly many terms in

    b = 3^(A_s+3) r_s − z_* 2^d_0 − Σ_{i<s} z_i 3^(A_i+3) 2^d_{i+1},

where A_i is the preceding count and z_*=(27r_0−b)/2^d_0 is
bounded. The only odd term on the right is the first, so deleting
vanishing subsums retains it. Its magnitude tends to infinity by
survival. This contradicts the fixed right-hand-side S-unit
finiteness theorem ([Evertse](https://archive.numdam.org/item/CM_1984__53_2_225_0.pdf)),
since all factors use a fixed finite set of primes. Deleting
boundedly many end vertices does not affect the conclusion.

At each retained large vertex the phase after modular division has
norm ≥1/(98Q). Averaging the product along the excursion tree
therefore contracts the transition row sum by a fixed factor at
each such vertex. Formally weight pair choices by the absolute
cosine, normalize every row and take the expectation of the product
of its old row sums. The uniform number of contractions gives o(1).
Multiplication by excursion mass proves the transfer.

## 3. Alignment of a competing path

Work on excursions with S_t≤B. Suppose protection fails. On a
path reaching y=T^t x by J take the last state w<x. Let j≥1 be
its remaining length, b its remaining odd count. Then x/2≤w<x
and from the next step all its states through y are ≥x. Write

    l=t−j,     L=max(l,0),    R=max(−l,0)≤M,    p=A_t−b.

The two multiplicative approximations to y give
3^p/2^l = (w/x)(1+O(J/x)). Thus p=αl+O(1), and p≥0 for l≥0
since 3^(−1)<1/2. Align U=T^L x and V=T^R w and set

    h=A_L−A_R(w)−p = S_L+O_M(1).

In the aligned pair the count gap h_i=h+A_i(U)−A_i(V)
ends at zero. Let m be the first aligned time with both equal
states and zero gap, possibly zero. We have m≤t−L.
At any i≤m put c_Z(i)=T^i Z/g_i(Z)−Z. From the product bound,

    0≤c_U(i)≪ m U/x,      0≤c_V(i)≪ m V/x.

Equality at m gives V=3^(−h)U+Δ, where
Δ=3^(−h)c_U(m)−c_V(m). Since V/x and 3^(−h)U/x are O_M(1),
|Δ|≪_M m.

Fix the first L bits of x. Then U=u+3^A_L q with u fixed and
q the unread binary quotient. For given h,m only O_M(1+m)
values of Δ are possible: h≤A_L+O_M(1), hence the fractional
part of 3^(−h)U ranges over a bounded list. For L>0 we even have
h≤A_L. Thus we can union bound over these offsets **before**
reading the remaining tilted bits. Each offset is a rational with
odd denominator. Test the ensuing paths in the binary integers
using the same parity branches. No conditioning on terminal
agreement is being made.

## 4. A late first synchronization is rare

Given the prefix and a candidate, expose the subsequent parities
of U as fresh Bernoulli(α) bits. At any date U_i=T^i U has a fresh
binary tail in the sense that any prescribed residue modulo 2^q
has conditional probability at most α^q by parity bijection.
V_i=T^i V is affine in U_i with slope 3^(−h_i) and a past-known
intercept. Thus the decision whether the next bits differ is
predictable (odd unit slope). At such a mixed step h_i increases
with probability α>1/2, otherwise decreases. Equal bits leave it
unchanged.

Uniformly for the physical candidates above, the tilted cost of
first synchronization at m≥1 is at most

    C_M exp(−c_M m^(1/4)).                                         (4)

More precisely this bounds a measurable test on the first m bits
necessary for such a physical synchronization. With ≥m^(1/4)
mixed steps, ending at gap zero has this cost by the biased walk
tail summed over possible numbers of moves, since h≥−O_M(1).
The sequence at predictable moves may be continued with fresh
bits if moves stop.

Otherwise |h|≤m^(1/4) is necessary. There must be a run of at
least c m^(3/4) equal bits before m, for large m. At its start i,
if h_i≠0 the run requires U_i≡V_i modulo 2 to the run length.
This specifies U_i up to a loss of ν₂(3^|h_i|−1)=O(m^(1/4))
bits, since |h_i|≤2m^(1/4). Use the residue bound and sum over i.
If h_i=0, V_i−U_i is a nonzero integer (earlier fusion excluded).
Its magnitude at a physical realization is bounded by

    g_i(V) |Δ+c_V(i)−3^(−h)c_U(i)| ≪_M m g_i(V).

Here g_i(V)=3^h g_i(U). Outside tilted cost O(exp(−c m^(1/3)))
all log gains of U through m are ≤m^(2/3) by the centered walk
maximal bound. So this nonzero difference is too small to be
divisible by 2 to the run length. This proves (4).

## 5. Summing the alignments

A successful alignment has |h|≤m, so S_L≤m+O_M(1). The tilted
cost up to L is O_M((1+m)^2 f(L)) by (2). From L+m the height
is O_M(1+m) and the remaining survival to height ≤B costs
O_{M,B}((1+m) f(t−L−m)). Include the candidate count, (4) and
the likelihood bound ρ^t. Summing over L for each m uses

    Σ_{L≤t−m} f(L) f(t−m−L) ≪ f(t−m) ≤ (1+m)^(3/2) f(t).

There are at most M+1 choices of the original alignment for L=0.
Thus m>A costs o_{A→∞}(1) F(t) at fixed M,B. For m≤A the part
with both L and t−L−m greater than A also costs o_{A→∞}(1) F(t):
the convolution restricted to this middle is O(f(t−m)/√A)
by splitting at half and summing the smaller index tail. The
polynomial factors in m are summable against (4), with m=0
charged trivially. All bounds apply also to actual starts after
the fixed lift factor 1+2^C.

It follows that, apart from these errors, a failure is witnessed
in one of two ways:

* An early meeting at i≤2A with a smaller visitor of length
  ≤i+M (use the first synchronization when L≤A).
* A visitor to y of length ≤2A+M (when t−L−m≤A).

Each witness conversely disproves protection for large t by
appending the common tail if necessary. This argument bounds the
exception by parity cylinders, so applies equally in arbitrarily
long samples used to compute natural densities.

## 6. Reading the tests and taking limits

The early test is finite affine arithmetic on x modulo fixed
powers of two and three. On each cell all source comparisons
stabilize for large x. For the terminal test put b₀=2A+M.
Outside arbitrarily small relative cost we can insist on at least
b₀ odd letters in the final fixed W bits by choosing W large.
Indeed under the tilt a lower count costs exp(−cW) for W≫b₀,
and the height at t−W is at most B+W. Apply (2) to that prefix,
then the likelihood bound. Thus y mod 3^b₀ is known from the
final W parities by the affine identity. Each legal terminal
visitor has source (y−c)/g with bounded c and one of finitely
many gains. Comparing with x reduces to comparing g_t(x) with
g, since y=g_t(x)(x+O(t)), g_t is bounded here and distinct
from g for t>b₀. The same logarithmic-form bound as in §1
separates the gains. Consequently the test uses only the allowed
end data. The odd modulus needed here or in the early test is
fixed before t grows.

For each fixed t the protected event has a natural density by
finite affine comparison. The same is true with the indicated
filters. The unrestricted event has density as well: increasing
the visitor deadline at fixed t, the error is bounded by the
clock-span argument times the half-survival density, O((1+J)F(J))
by counting complete periods. Compare the sample protected
event and its density by §2 with the local tests. At fixed M first
choose B, then A and W large, then pass to large t. Their error
can be made arbitrarily small in units F(t). Finally (3) costs
O((M+1)ρ^M) in those units. Let M increase to prove (1).

Subtract consecutive tails for H=t. For H=t<D subtract H>t
from H>t−1 with D>t. On H>t−1 the extra requirement D>t reduces
to a test of the next bit and terminal gain by §1. This proves
both atom assertions.

**Finite check.** For k=12,15,18, t=k+2, M=4, I inserted the
first t+M+1 states of each x≤2^k in increasing source order,
retaining the smallest incoming clock at each state and testing
before insertion. The numbers with D>t were 186, 1059 and 6797 and
the protected counts were 63, 343 and 2211. Testing only the two local
windows in §5 at A=4 missed 0, 35 and 408 failures respectively.
At A=6 these counts were 0, 0 and 33. At A=8 all were zero. These test the finite reduction,
not its limiting error.

**Scope.** The drift argument uses the unequal probability of
the two letters and tolerates a change to the mirror or +5 in
the offset estimates on large paths. The half-drop coding would
need adjustment for small states of +5. No step rules out a
cycle or an escaping component with a least member. The proof
does not give a rate or a fixed positive fraction of extra bits.
