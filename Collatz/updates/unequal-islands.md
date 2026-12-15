# The cost of changing the odd count inside a parity match

**Paper proof using Evertse's theorem.** No high-state floor, distinct
correction lemma or Lean certificate. Logs are binary, λ=log 3 and
β=λ−1. Use T_q on integers, halving even inputs and sending odd z
to (3z+q)/2, with fixed odd q.

## A consequence for escape

Suppose a positive escaping orbit has a window of L steps from date i
with log heights uniformly o(L), along some sequence L tending to
infinity. Suppose a second window from j differs only within boundedly
many intervals of total width o(L). There is **no** condition on the
numbers of ones gained or lost. Then

    j > i   implies   j−i ≥ (1+1/β)L − o(L),
    j < i   implies   i−j ≥ 2L − o(L).

For instance if the first L steps are this low, for every fixed
0 < a < 1+1/β = 2.7095… the minimum Hamming distance from that word
to any window starting at dates 1 through floor(aL) tends to infinity
along those scales. The same holds for any choice of the low window
and the indicated forward offsets. There is no assumption of a global
limiting odd frequency. An individual return to low height does not
guarantee the whole preceding window is low.

Compare [two-place echoes](two-place-echoes.md) for a global density
hypothesis and [PR 186](https://github.com/AnarchoSystems/Collatz/pull/186)
for pairwise separation at selected scales. The arithmetic below
extends the comparison in [rStation 276, §§3–4](https://rstation.ai/problems/collatz/papers/276)
to unequal local odd counts by paying for a state at the changed
interval. The synchronized case in that manuscript has stronger
uniformity in the size of the data.

## Two paths

Fix a finite prime set S containing 2 and 3. Write R(z) for the absolute
value of a nonzero integer after stripping all primes in S. Let x,y be
two paths of length L with |x₀|,|y₀| ≤ 2^(BL) for fixed B. Write
d_t=x_t−y_t and assume d_L ≠ 0. Cover the parity mismatches by at most
r disjoint half-open intervals [s,e) inside [0,L), with r fixed.
Omit intervals containing no mismatch. Write a,b for the odd counts
on such an interval for x,y and C_x,C_y for their corrections, so

    2^(e−s) x_e = 3^a x_s + C_x

and likewise for y. Choose k=a or b **independently on each interval**.
Define

    F = 2^(e−s) d_e − 3^k d_s
      = C_x − C_y + (3^a−3^b) · (y_s if k=a, x_s if k=b).

Uniformly as L grows,

    L ≤ v₂(d₀) + log R(d₀) + Σ log R(F) + o(L).                 (1)

The first two terms together are at most log |d₀|. In particular with
at most r single-bit errors the cost per mismatch at t is just

    min(log R(2x_t+q), log R(2y_t+q)).

A large state can therefore be inexpensive. For example, on any two
noncoalescing segments with L-bit scale log heights O(L), if d₀ is odd
and has R(d₀)=2^o(L), and there are between one and r mismatches,
at some mismatch **both** shifted states have R at least
2^((1/r−o(1))L). For equal counts a=b the state term disappears
altogether, even for an interval as wide as a fixed fraction of L.

## Proof of (1)

Outside the intervals use ordinary single steps with common parity k
and zero correction in the difference equation. Let A be the sum of
all selected k, and A_e the sum through the step ending at e. Thus

    X + Σ U = Z,      X=3^A d₀,    U=2^s 3^(A−A_e) F,
                      Z=2^L d_L.

If the first mismatch in [s,e) is at t then v₂(d_s)=t−s, since
each agreeing step consumes one factor of two and d_t is odd.
Hence v₂(F)=t−s and v₂(U)=t. These latter orders are distinct and
less than L. In the zero sum with entries X, the U's and −Z, no
proper nonempty subsum vanishes. Indeed take the side without X.
Its entries have distinct binary orders. If there are no mismatches
the assertion follows from 2^L dividing d₀.

Divide all entries by their positive gcd g, obtaining a primitive
tuple P of maximum absolute value H. By
[Evertse, On sums of S-units and linear recurrences, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf),
for each ε in (0,1) the product of R over its entries is at least
a positive constant times H^(1−ε). Indeed the exceptional primitive
nondegenerate tuples are finite for each fixed dimension and S,
and we have only finitely many dimensions. On the other hand

    R(Z/g) ≤ H · 2^(v₂(g)−L),        v₂(g) ≤ v₂(d₀),
    R(X/g) ≤ R(d₀),                  R(U/g) ≤ R(F).

Combining gives (1) with error ε log H + O_ε(1), since log H = O(L)
by the growth bound on the inputs and the affine identities. Send ε
to zero. This uses the qualitative rough-part argument of Remark 4.1
of rStation 276. No uniformity for unbounded B or r is inferred.

## Returning to the low window

For the forward assertion it suffices to consider j−i=O(L) since
larger offsets are harmless. For the backward assertion likewise.
In either case both starts have log size O(L) by the bounded step
ratios along the escape. Use x for the low window and y for the
other regardless of chronological order. Distinct states never
coalesce at equal offsets. Choose k=b throughout. Each F has log
magnitude o(L), since x_s has that bound and each correction is at
most |q|(3^(e−s)−2^(e−s)) in magnitude by induction. Thus (1) forces
log |d₀| ≥ L−o(L), giving log y₀ ≥ L−o(L).

The two windows have the same log increments to within o(L) in
total absolute discrepancy. Indeed outside the exceptional intervals
the parity agrees and each odd increment is β+o(1) along escape,
with a bounded initial segment harmless. Consequently log y_t ≥
L−o(L) throughout. The windows are disjoint. If y is later, going
from the end of x to the start of y takes at least L/β−o(L) steps
by the upper slope β+o(1). In reverse chronological order the fall
from the end of y to the start of x takes at least L−o(L) steps
by the lower slope −1−o(1). This proves both inequalities.

**Scope.** The same arithmetic applies on a least cycle to different
phases, and the window argument applies as the minimum goes to
infinity. The mirror and +5 obey the same bounds. This gives no
sign discrimination. No recurrence forcing such a pair of windows,
or forcing the existence of low windows on an escape, is known here.
