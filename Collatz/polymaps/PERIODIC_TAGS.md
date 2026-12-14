# Which rational cycles can produce long runs of prime codes?

**Paper proof.** The lifting criterion and the counting of exact
links below are elementary. Two density results also use cited
theorems, stated where used. No part is claimed as a Lean theorem.

Fix odd integers a≥3 and b≠0. Work on positive odd integers with

    2^e y = ax+b,      e≥1,      y odd.

Use only segments where this is defined. Fix a finite prime set S
and a finite nonempty set T of rational tags. A visit means
x=s+u with s in T and u a positive rational supported on S in both
numerator and denominator. Choose one representation per visit.
For selected visits x=s+u, y=t+v separated by h≥1 odd jumps with
E total divisions by two, the link is **exact** if

    v = a^h 2^(−E) u.

This holds precisely when the same affine word sends s to t.
Selection can skip visits. All time and density statements below
count odd jumps and odd states.

## Classification

Use also the odd map on rationals with odd numerator and denominator,
allowing either sign. Divide az+b by its exact power of two, stopping
if the numerator vanishes. For a rational cycle C of least odd period
k, let E be the sum of its k division exponents and r=|C ∩ T|.
Call C admissible when r≥1 and some tag p/q on it in lowest terms,
q>0, satisfies both conditions

1. S contains 2 and all primes dividing a or q.
2. The residue −p lies in the subgroup of units modulo q generated
   by the primes in S coprime to q. This is automatic for q=1.

There are at most |T| such cycles by determinism. The criterion
does not decide whether a given rational tag ever returns.

* Arbitrarily long runs of exact links across starting values exist
  **if and only if** an admissible cycle exists. They can be realized
  with every intervening integer distinct.
* For N consecutive pairwise distinct odd states, let F(N) be the
  maximum fraction of visits over all starts. Then

      lim F(N) = max_C r/k.                                         (1)

* On a **single escaping path** the upper asymptotic density of
  visits satisfies, with L=log₂(a/2),

      upper density ≤ max_C r / (k + E/L).                          (2)

Both maxima range over admissible cycles and equal zero for an
empty family. Indeed r≤k. The second bound is at most L/(L+ρ) where ρ is the
minimum E/r if any cycle qualifies. Keeping k and E from the same
cycle accounts also for untagged phases. No sharpness on escape
is asserted.

## Necessity and lifting

A repeated tag in an exact run supplies a closed rational word.
If its length is h and its exponents e_i, with P_i the sum of
exponents before step i (indices from zero), the initial tag s obeys

    (2^E − a^h)s = b Σ_{i<h} a^(h−1−i) 2^P_i.                     (3)

The denominator on solving is odd and nonzero. The numerator is
odd because only the first term of the sum is odd. Each intermediate
rational satisfies the rotated formula, hence is odd and nonzero.
Thus every division exponent really is exact. This is a cycle of
the rational odd map, possibly traversed repeatedly. Compare
[Lagarias on rational cycles](https://doi.org/10.4064/aa-56-1-33-53)
and the integral parity realization in [Family](../Family.lean).

The ratio between the two payloads is a^h/2^E in lowest terms.
It forces the required primes of 2a. At the first occurrence of
p/q the payload is (qx−p)/q in lowest terms. Its denominator
forces the primes of q, and its positive numerator gives condition
2. Every run with at least |T| links repeats a tag.
A cycle reached in this way may have smaller least period than h.

Conversely choose a positive integer d supported on S, coprime
to q and congruent to −p modulo q. Such a product exists because
in a finite group inverse powers can be replaced by nonnegative
powers. For q=1 take d=1. Fix any desired length n. Let s_i be
the actual rational cycle starting at p/q, and P_i its cumulative
division count through i jumps. Choose arbitrarily large M>P_n
with 2^M ≡ 1 modulo q. Set

    x_i = s_i + a^i 2^(M−P_i) d/q,      0≤i≤n.

The initial state is integral by the congruence. Every displayed
state is rational odd because the perturbation has positive binary
valuation. The states satisfy the same recurrences by substitution.
Inductively an integer predecessor gives an integer successor since
division by a power of two leaves an odd rational with no other
possible denominator. Thus all exponents are correct. For fixed n
the states are positive and pairwise distinct for large M. Indeed
their slopes in 2^M are positive and distinct by oddness of a>1.
The perturbations stay supported on S, so every marked phase is a
visit, and all links between such phases are exact. Untagged phases
need not be visits. This proves the equivalence and the lower bound
in (1), by taking n=N−1. Even without admissibility, arbitrarily
long distinct windows exist by choosing x₀ satisfying
(a−2)x₀ ≡ −b modulo 2^M. For M>N the first N states follow
e=1 by the affine recurrence for (a−2)x+b, and one may take
x₀ large enough for strict increase.

## Counting complete and incomplete returns

On an exact run erase a subpath between two equal tags whenever
one exists, keeping the joined vertex. This is bookkeeping on
rational words. The remaining links still map their source tag
to their target tag. The original integer payloads need not agree
at the join. Each erased closed word still has odd phases by (3),
and is admissible since its initial tag occurred at an integer
visit and every exact link forced the primes of 2a. If it traverses
C a total of j times, its length is jk, its divisions jE and its
number of links at most jr, counting source phases without the
terminal duplicate. The path left after erasure has fewer than |T|
links, whatever their lengths.

Consequently, for a run with l links, w odd jumps and f divisions,
writing α and β for the right sides of (1) and (2),

    l ≤ α w + |T|,       l ≤ β (w + f/L) + |T|.                     (4)

No charge for a full period is made on a partial return.

## Distinct finite windows

For each fixed H, an inexact link with h≤H lands at a bounded
integer B_H or below, uniformly across all starts. Here is the
input from the [bounded-gap argument](https://github.com/AnarchoSystems/Collatz/pull/60).
Write

    v − a^h 2^(−E) u = a^h 2^(−E) s − t
                        + b Σ_{i<h} a^(h−1−i) 2^(P_i−E).

Every term on the right is bounded separately in absolute value.
All nonzero terms on both sides belong to a fixed finitely
generated multiplicative group after adjoining −1, 2, a, b and
nonzero tags to the S-units. Move terms to one side and take a
minimal vanishing subsum containing v (partition into minimal
blocks). Dividing the remaining terms by −v gives a sum of one
with no vanishing subsum. By [Evertse, Schlickewei and Schmidt,
Theorem 1.1](https://arxiv.org/pdf/math/0409604#page=2) applied
to the corresponding product group there are only finitely many
such tuples for each length through H+3. Length one is immediate.
Inexactness forces some right-hand term into the block, so its
ratio to v is bounded away from zero. This proves the assertion
without an effective B_H.

Select every visit in the window. At most B_H inexact links
of length ≤H occur by distinctness, and at most N/H longer ones.
For I inexact links there are at most I+1 exact runs. Summing
(4) gives at most αN + (1+|T|)(I+1) visits. Let N tend to
infinity with H fixed, then let H tend to infinity. This proves
(1). In particular if there is no admissible cycle, even the
supremum of densities in moving windows on an escape tends to zero.

## Escape and the two different costs

The real drift and the binary valuation change on an exact link
are different. For D clearing all tag denominators,

    log₂ v − log₂ u = h log₂ a − E,
    ν₂(Dv) − ν₂(Du) = −E.

There is no log₂ a gain in the second identity because a is odd. The valuations are
nonnegative integers since Du,Dv are positive integers. Thus a
run starting at z has f ≤ log₂ z + O(1), even for positive real
drift. Its last state x satisfies log₂ x=O(1+log₂ z), since w≤f
and each jump multiplies by at most a+|b|.

We use the inexact recovery estimate from
[#65](https://github.com/AnarchoSystems/Collatz/pull/65).
For clarity here is a derivation with its external input.
On an inexact link from x to y let m be its minimum, endpoints
included, and R=2^E v/(a^h u). The prime exponents of R have
absolute value O(h+log₂(2x)) since 2^E y ≤ (a+|b|)^h x
and Du,Dv are bounded by constant multiples of x,y.
For R≠1 supported on fixed primes, [Matveev in Bordellès et al.,
Lemma 2.1](https://arxiv.org/pdf/1706.09804#page=6) gives
|R−1| ≥ c (h+log₂(2x))^(−d) with fixed c,d>0 by taking those
primes with nonzero exponent as bases. For m larger than a
sufficiently large constant times h,

    R = (1−t/y)/(1−s/x) · ∏_{i<h} (1+b/(a x_i))

gives |R−1|=O(h/m) by taking logs, where x_i denotes the i-th
state of this link. Thus m ≤ C h (h+log₂(2x))^d in either case.
Iterating the upper bound y_next ≤ (a/2)y_current + |b|/2
from the minimum gives y ≤ (a/2)^h (m+|b|/(a−2)).

Select all visits. If infinite, there are infinitely many inexact
links since each exact run uses finite binary valuation. Write z₀
for the first visit and z_i for the landing of the i-th inexact
link, i≥1. Put Z_i=log₂ z_i. Each exact run from z_i followed by
an inexact gap h_i gives, by the preceding estimates,

    Z_(i+1) ≤ L h_i + C' log₂(2+h_i+Z_i).

For n such gaps let U=Σ_{i<n} h_i and V=Σ_{i=1}^n Z_i. Bounding
the log term by ε(h_i+Z_i)+C_ε gives

    (1−ε)V ≤ (L+ε) U + ε Z₀ + C_ε n.

On escape Z_i tends to infinity, so n=o(V). Taking limits and
then ε down to zero gives n=o(U) and V ≤ L U + o(U).
For a prefix through n gaps, including any portion of the next
exact run, the combined exact divisions are at most
Z₀+V+O(n+1) ≤ L U + o(U). Write W for the exact jumps.
By (4) the visit count is at most

    1+n + β (W + U + o(U)) + |T|(n+1).

There are at least 1+U+W observed states. Prefixes stopping
between visits can only lower density. This proves (2), including
the cost of all incomplete periods.

## Examples, signs and limitations

For a=3, a positive tag and b=1, (3) implies 2^E>3^k on
every admissible cycle. With all tags positive, E/r ≥ E/k >
log₂ 3, uniformly over the finite nonempty family. Hence (2)
is strictly below L/(L+log₂ 3). The positive correction and
positive tag are used here. The mirror has the opposite inequality
on positive cycles. The +5 rule has the same sign as +1.

Take S containing 2 and 3. With the singleton positive tag 1
the ordinary map has k=r=1 and E=2. The mirror has E=1.
The +5 map with tag 5 has E=2. All give (1) equal to one, while
(2) gives respectively L/(L+2), L/(L+1), L/(L+2).
The mirror payload grows by 3/2 yet loses one binary factor.
For mirror tags {5,7} the rational cycle is 5 → 7 → 5 with
exponents 1,2. Here (2) gives 2/(2+3/L). With only tag 5 the
two bounds become 1/2 and 1/(2+3/L). Negative tags matter too.
The ordinary tag −1 gives E=1 as in
[Yang's example, §7](https://doi.org/10.5281/zenodo.22554650).

**A residue obstruction.** For the ordinary rule 1/253 is a fixed
rational tag with e=8 since 3+253=256. Take S={2,3,11,23}.
Modulo 23 the only available generators coprime to 253 are 2 and
3. But 3≡2^8 and 2^11≡1, so they cannot generate −1. In fact
this tag has no integer visit. Adjoining 7 suffices because
252=2²·3²·7 represents −1 modulo 253. Arbitrarily long distinct
windows then have density one with this singleton tag.

**Cycles versus escape.** The rational cycles govern long runs
of an encoding, including runs along finite integer trajectories
that need never close during observation. No fixed initial
integer supports infinitely many consecutive exact links. An
actual integer cycle may instead repeat inexact links at small
values. For instance the ordinary state 1 with tag 0 and payload
1 does so. Neither density argument excludes general integer
cycles or escape. The distinct windows give no lower bound for
visit frequency on any one escaping path, or for time to enter
an eventual cycle if the start could already be periodic.
