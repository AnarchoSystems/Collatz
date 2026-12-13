# A dynamical interface between binary and ternary digits

[DigitGrid.lean](DigitGrid.lean) gives a family of identities on whole
paths. Write x_i=T^i(n), and let a count the odd inputs in [i,i+t).
Then for the ordinary map and for the mirror separately,

    floor(x_(i+t)/3^a) = floor(x_i/2^t).

This is exact equality of integers. In particular x_i<2^t if and only
if x_(i+t)<3^a. The discarded binary digits determine the parity block.
The remaining high part is preserved when the new low ternary digits
are removed. This equality holds simultaneously for every cut i.
It follows by iterating the one-step property. At odd input 2u+1
the output is 3u+2 for the ordinary map and 3u+1 for the mirror.

## A sign-sensitive potential

Let s_b count the sum of base-b digits. Put

    G(x) = sum over i≥0, j≥1 of floor(x/(2^i 3^j)),
    E(x) = 2(x−G(x)).

The grid is finite for each integer. The checked row and column
recursions yield

    E(x) − E(floor(x/2)) = s_3(x) + (x mod 2),
    E(x) − E(floor(x/3)) = 2 s_2(floor(x/3)) + 2(x mod 3).

Subtract along an orbit. With p=x mod 2 the ordinary increment is
p(2s_2(x)+1)−s_3(x). The mirror increment is p(2s_2(x)−1)−s_3(x).
Thus for any ordinary cycle

    sum s_3(x_i) = 2 sum_{odd inputs} s_2(x_i) + number of odd inputs.

The mirror has a minus instead. The following small controls are
direct calculations. The general identities are checked in Lean.

| Map and start | Ternary sum | Odd-input binary sum | Odd count |
| --- | ---: | ---: | ---: |
| Ordinary 1 | 3 | 1 | 1 |
| Mirror 5 | 8 | 5 | 2 |
| Mirror 17 | 45 | 26 | 7 |
| Translation +5 at 23 | 19 | 11 | 3 |

The last row fails the ordinary equality. Already 23 goes to 37,
whose quotient by 3 is 12, whereas floor(23/2)=11. The general
factory cannot preserve this particular high part at an odd step
with positive odd translation above one.

For an escape the cumulative ordinary increments tend to infinity
because E(x)≥k+1 whenever x≥2^k (`lower`). This telescoping fact does
not supply a sign bound on the cumulative increments. To make
progress one needs constraints on the joint histories of the two
digit systems beyond these scalar sums.

## The whole distribution of leading strings

[PrefixFlow.lean](PrefixFlow.lean) works with any integer weight f≥0
on positive integers, extended by f(0)=0. Let P_b(x) sum f on the
nonempty leading strings of x in base b, interpreted as integers.
Let G_f(x) sum f(floor(x/(2^i 3^j))) over i,j≥0. The grid in this
section includes j=0. Both signs satisfy

    G_f(Tx) + P_3(x) = G_f(x) + (x mod 2) P_2(Tx).

Delete the row i=0. On odd steps add a column j=0. The remaining
rectangles agree entry for entry by floor(Tx/3)=floor(x/2) for
odd inputs. The ordinary and mirror formulas use different Tx.

* `cycle` says the ternary prefixes of all states in a lap form
  exactly the same multiset of integers as the binary prefixes of
  the odd-step outputs. Use the indicator of each q≥1 as f.
* `escape` says that on an escape the cumulative binary count minus
  the cumulative ternary count tends to **positive infinity** for
  each fixed q≥1, and more generally for any fixed nonzero weight.
  Arbitrarily late times are covered, not just a subsequence.
  This statement concerns the difference of counts, with no division
  by elapsed time.
* The key arithmetic lemma `hit` finds q as a mixed truncation of
  every sufficiently large x with a bounded number of ternary
  deletions. Approximate 1 from above by 2^e/3^j and cross the
  interval from q to q+1 using its successive powers. More disjoint
  ranges of ternary deletions become available as x grows. Thus
  `cofinal` gives G_f(x) tending to infinity.

This transport identity is exact and telescopes. The discrepancy for
one finite segment equals G_f(end)−G_f(start). In particular a proof
of growth from it alone would be circular. An application must exploit
a property of which prefixes actually occur together. The unsigned
formula works for both signs and even for arbitrary choices of the
last ternary digit on odd steps, as captured by `Local`.

## A barrier for nonnegative prefix weights

**Paper proof, separate from the Lean identities.** Even allowing
arbitrary nonnegative real weights f(q), suppose f is nonzero and
G_f(Tx) ≤ G_f(x) for every sufficiently large ordinary input x.
Write M(N)=Σ_{1≤q≤N} f(q)/q. Then for all sufficiently large integers k,

    M(2^k) ≥ 2 M(2^(k−256)).

In particular no bounded weight, finite set of prefixes, polynomial
in the digit length, or even f(q)=q^o(1) can work. Along dyadic cutoffs
N, the largest weight up to N must be at least a constant times
N^(1/256)/(1+ln N). The exponent is intentionally conservative.

**Proof.** By the one-step grid identity (a finite sum also for real
weights), odd inputs require P_3(x) ≥ P_2((3x+1)/2). Sum this inequality
with weight 1/x over odd x from 1 through N=2^k. Allow a fixed additive
constant C≥0 on the left for finitely many exceptions.

For any 0<A<B the sum of 1/x over positive odd integers in [A,B)
differs from (1/2)ln(B/A) by at most 1/A. Indeed for each u in [A,B]
the count in [A,u) differs from (u−A)/2 by at most one. Integrate
this bound against du/u² and include the endpoint term at B divided
by B, using 1/x = 1/B + integral from x to B of du/u².

Fix q≤N and put w=ln(1+1/q), r=log₂(N/q).

* On the ternary side the eligible inputs at depth j lie in
  [3^j q,3^j(q+1)). Extending the last interval can only increase
  the sum. There are at most 1+(ln 2/ln 3)r layers, each contributing
  at most w/2 + 1/(3^j q), before multiplication by f(q).
* On the binary side keep only complete layers 2^i(q+1)≤N.
  There are at least r−1 of them. The x-interval has endpoints
  (2·2^i q−1)/3 and (2·2^i(q+1)−1)/3. Its logarithmic length is
  at least w, and its left endpoint is at least 2^i q/3.
  Each layer contributes at least w/2 − 3/(2^i q).
  Omitting q>N and incomplete layers is valid by nonnegativity.

The geometric error sums are at most 1.5/q and 6/q. Since
ln 2/ln 3 < 2/3 and 1/(2q) ≤ w ≤ 1/q, the binary coefficient
minus the ternary coefficient is at least (r/12 − 8.5)/q. Hence

    Σ_{q≤N} (f(q)/q) log₂(N/q) ≤ 102 M(N) + 12 C.

A fixed q with positive weight makes the left side grow without
bound. Thus eventually the right side is at most 128 M(N).
Keeping only q≤N/2^256 on the left proves the doubling claim.
Iterate it and use Σ_{q≤N} 1/q ≤ 1+ln N to get the maximum bound.

**Scope.** The obstruction concerns pointwise nonincrease outside a
finite set. It leaves open signed weights, tests on selected states,
and cancellation over several steps. Replacing +1 by −1 changes
the binary interval endpoints to (2·2^i q+1)/3 and
(2·2^i(q+1)+1)/3. Their logarithmic length loses at most 1/(2·2^i q),
so the same doubling argument works with slightly larger error terms.
The obstruction is therefore not a sign separator. Its use is to
avoid searching for bounded positive prefix weights as a proof of
ordinary Collatz.
