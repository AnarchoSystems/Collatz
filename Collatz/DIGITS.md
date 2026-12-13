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
