# Counting shifted visits on distinct windows

**Paper argument.** The count of classes is elementary and independent
of open inputs. The bound for general overlapping classes uses the
rational return premise stated below from [#66 and its paper proof
#67](https://github.com/AnarchoSystems/Collatz/pull/67). No Lean
verification is claimed.

The starting point is the prime-power return method in the
[rStation 138 manuscript, §§2–3](https://rstation.ai/problems/collatz/papers/138).
We use it as background and prove the estimates here directly.
Translation introduces zero return differences. Counting visits
as though those differences were nonzero can give a false power
saving, even for one tag. We first count classes within which
the differences vanish, then account for their interleaving.

## Window and bounds

Take odd integers a≥3 and b≠0. Consider N≥1 pairwise distinct
positive odd integers x₀,…,x_(N−1) in trajectory order with

    2^e_i x_(i+1) = a x_i + b,      e_i ≥ 1,      P_j = Σ_{i<j} e_i.

Fix a nonempty finite set T of t rational tags. Choose any set S
of r primes, even after seeing the entire window. At a visit choose
one s_i in T such that x_i−s_i is positive and is an S-unit.
This means its numerator and denominator have no prime factors
outside S. Count a time only once, regardless of possible assignments.
Let m count these visits. Define

    D = a positive common denominator of T,     J = max_{s∈T} |Ds|,
    M = a + |b|,       B = 2J + D|b|,
    V = P_(N−1) + (N−1) log₂(aB).

At assigned times set y_i=D(x_i−s_i), a positive integer.
Group visits by equality of the rational number

    c_i = 2^P_i (x_i−s_i) / a^i.

Write g for the number of classes. For every integer K≥1,

    g ≤ t K^r + r (1 + V/K).                                        (1)

If no class repeats a tag, m ≤ t g. More generally, under the
rational return premise below, let α be the largest fraction of
tagged phases on any admissible cycle, zero if none. For an integer
H≥1 with 2^H > 2(D+J) M,

    m ≤ α N + (H+4) t g.                                            (2)

In particular for fixed a,b,T,r the error is O((1+V)^(r/(r+1)))
uniformly in the prime choices. Take K=ceil((1+V)^(1/(r+1))).
When r=0, directly m≤t since the only payload is 1.

## Counting representatives

Take one representative from each class. For two of them with
i<j put h=j−i and E=P_j−P_i. The gap identity by substitution is

    Δ = 2^E y_j − a^h y_i
      = a^h Ds_i − 2^E Ds_j + Db Σ_{l<h} a^(h−1−l) 2^(P_(i+l)−P_i).

The sum starts at l=0. It is at most 2^E (a^h−1)/(a−1)
by the geometric sum. Consequently

    0 < |Δ| ≤ 2^E a^h B.

Nonvanishing follows exactly from c_i ≠ c_j. We do not assume any
prime support condition on Δ itself.

For each p in S list, in time order, representatives for which
p^K divides y_i. Between two consecutive entries in this list,
p^K divides Δ. Thus K ≤ E + h log₂(aB). These gap costs sum
to at most V for this p since their edge sets are disjoint.
At most 1+V/K representatives occur in each list. This works
unchanged for 2, for primes dividing a, and for primes dividing D.

All remaining representatives have their r valuations in
{0,…,K−1}. Off S the valuations of y_i are exactly those of D
by the visit definition. Each vector therefore fixes y_i and
allows at most t representatives since (y_i,s_i) fixes x_i.
This proves (1). Gap costs may repeat without restriction.

**A direct application without a classification premise.** For
a=3,b=1 and T={5,17,23} there is no repeated tag within a class.
Indeed a repeated tag s gives a word of the trajectory's affine
branches sending s to itself. For these odd integer tags the word
must follow the actual odd orbit. Working backwards from an odd
rational endpoint, each predecessor (2^e z−b)/a is rational odd
(odd numerator and denominator), so each exponent was exact.
The three odd trajectories are

    5 → 1,       17 → 13 → 5 → 1,       23 → 35 → 53 → 5 → 1,

and 1 stays fixed. Hence m ≤ 3g. The same test applies to any
finite list of positive odd tags certified to reach 1 without
including 1 itself. It is the return test that uses the ordinary
rule. For the mirror 5 and 17 return, and for +5 both 5 and 23
return. The class count (1) is independent of this distinction.

## Summing the classes

**Rational return premise from #67.** Use the odd map on rationals
with odd numerator and denominator, stripping the exact power of
two from az+b and stopping at zero. A cycle of least odd period k
is admissible if it contains a tag p/q in lowest terms, q>0,
with S containing 2 and all primes of aq, and −p modulo q generated
by the primes in S coprime to q (automatic for q=1). We use the
necessity direction of the classification as a premise. A closed
word of exact links through a repeated tag follows an admissible
rational cycle, including every intermediate odd phase. We do not
assume the existence of any particular cycle. For α take the
maximum of |T ∩ C|/k over those cycles C. At most t cycles qualify.

For a class with value c put

    z_i(c) = x_i − c a^i / 2^P_i

at **every** index, including those assigned to other classes.
These rational phases follow exactly the same affine branches as
the integer path, and equal the assigned tag at each visit of this
class. The formula also shows that different classes have different
phases at every single index.

Discard classes without a repeated tag at a cost of at most t
visits each. In each remaining class take the interval from the
first to the last occurrence of any tag repeated in that class
(the two extreme tags can differ). At most t visits of the class
lie outside. Both endpoints are periodic rational phases by the
premise. Backward propagation of oddness as above shows that the
entire interval follows the unique rational odd trajectory from
its left endpoint. In particular it lies on one admissible cycle
of period k. Every phase has denominator dividing D since advancing
from the first tag introduces only powers of two which must cancel.

**Overlap lemma.** Remove the last Hk indices of each interval
(or the entire interval if shorter). This loses at most Ht visits
of its own class since each k consecutive phases include at most
t tags. At any remaining index i of an interval ending originally
at j, the integer

    D(x_i−z_i(c))

is divisible by 2^(Hk). Indeed its product by a^(j−i) equals
2^(P_j−P_i) D(x_j−z_j(c)), and a is odd and P_j−P_i ≥ j−i ≥ Hk.

Among trimmed intervals containing i choose one of shortest period
k, with class c. If a surviving visit at i has class d of period
k'≥k, then D(z_i(c)−s_i) is divisible by 2^(Hk), by applying
the preceding conclusion to both intervals. Even if i is unmarked
in class c, the phase z_i(c) is fewer than k steps from its original
left tag along the cycle, reducing the time modulo k. Thus

    |D z_i(c)| ≤ (D+J) M^k

by iterating the bound max(1,|z'|) ≤ M max(1,|z|). Consequently
|D(z_i(c)−s_i)| ≤ 2(D+J) M^k < 2^(Hk). The difference vanishes.
Since z_i(d)=s_i, the explicit phase formula gives c=d. This
proves that only the chosen class can contribute a surviving visit
at that index. The intervals themselves need not be disjoint.

Cut the window at each trimmed interval's start and just past its
end. There are at most 2g nonempty pieces with an active interval
when g>0, since each such piece starts at a cut. On each choose
one shortest period consistently. Over a piece of length w the
chosen cycle accounts for at most α w + t visits by complete
periods and a remainder. Summing and restoring the discarded
visits proves (2), with slack. When g=0 it is immediate.

**Effectivity.** For a cutoff Q≥1, iterate the rational map from
each rational odd tag for at most Q odd steps, testing returns to
that tag and the finite prime and residue conditions. Let α_Q be
the maximum from the cycles found, defaulting to zero. Then

    α_Q ≤ α ≤ max(α_Q, t/(Q+1)).

Thus the leading coefficient can be bounded to any desired precision
without deciding nonreturn. In particular, if the observed count
exceeds the right side of (2) with α replaced by t/(Q+1), the
finite search must find a qualifying cycle of period at most Q.
This does not yield a general algorithm for deciding whether α=0.

## Escape, cycles and simulation time

**Escape.** Multiplication of the individual inequalities
2^e_i x_(i+1) ≤ M x_i gives

    2^P_(N−1) x_(N−1) ≤ M^(N−1) x₀.

Hence V ≤ log₂ x₀ + (N−1) log₂(MaB). On a fixed escaping
orbit V=O(N), so (2) gives αN + O(N^(r/(r+1))) with fixed data.
Even S may vary with N at fixed cardinality, using the corresponding
α each time. This estimate has an initial height cost across starts.
The qualitative height-uniform limit from #67 and its smaller
asymptotic coefficient on escape use different arguments.
For example α=1 is possible for tag −1 on the ordinary map
when 2,3 are allowed. The present bound then gives no saving
on the total number of visits.

**Cycles.** On a simple odd lap of length N, use the N distinct
states and the closing edge only for the budget. The factor x₀
cancels against x_N, so P_N ≤ N log₂ M and V ≤ N log₂(MaB).
This removes the height cost. In particular with no repeated tag
possible in a class and fixed t,r,a,b,T, a cycle with a fixed
positive fraction of visits has effectively bounded odd period.
There is no exclusion of cycles avoiding these codes.

**Computational interpretation.** For r≥1 with no repeated tag
possible in a class, (1) gives

    N + log₂ x₀ ≥ c m^(1+1/r)

for an effective c>0 depending on a,b,T,r. Thus if m distinct
instructions are recorded at m visits on a nonrepeating segment,
the elapsed odd jumps N−1 plus the initial bit length must pay
this cost. This is a restriction on such encodings. It gives no
hardness result for deciding convergence and does not bound the
largest integer by the number of instructions.

## Arithmetic checks

For each row take S to include all prime divisors of x and x+b
over the listed states. Use a single tag per column and take a=3.
These are the class counts starting at the displayed first state.
The last exponent in the list closes the lap and is excluded from
the class comparison.

| b | odd states | exponents | g for tag 0 | g for tag −b |
|---|---|---|---|---|
| 1 | 1 | 2 | 1 | 1 |
| −1 | 5,7 | 1,2 | 2 | 1 |
| −1 | 17,25,37,55,41,61,91 | 1,1,1,2,1,1,4 | 7 | 2 |
| 5 | 5 | 2 | 1 | 1 |
| 5 | 23,37,29 | 1,2,2 | 3 | 2 |

For tag zero the return correction has constant nonzero sign.
For tag −b, the one-step difference 2^e(x'+b)−3(x+b) equals
b(2^e−2), so the class value changes in just one direction,
exactly at exponents greater than one. This also verifies the
counts directly. The mirror and +5 examples illustrate why the
effective class count alone cannot separate the ordinary rule.
