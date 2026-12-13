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
