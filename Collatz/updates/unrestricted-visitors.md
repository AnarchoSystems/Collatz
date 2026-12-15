# First meetings up to the binary clock, with unrestricted visitors

**Paper proof with a [Lean core](../VisitorClock.lean).** Let T halve
evens and send odd x to (3x+1)/2. Let H(x) be the first i≥0 at which
T^i x is visited by a smaller positive start, at **any** time. Write
D(x) for the first time strictly below x. Missing times are infinite.
Put

    k = floor(log₂ X),  α = log₃ 2,  θ = H₂(α),  ρ = 2^(θ−1),
    F(j) = ρ^j (j+1)^(−3/2).

Here H₂ is binary entropy, θ=0.949955… . Let d_t be the natural
density of H>t. Uniformly for integers 0≤t≤k,

    #{x≤X : H(x)>t} = X d_t + O((1+k−t) X F(k)).                  (1)

The error holds **jointly for the entire length-t parity word
and the next bit**. More precisely, we may impose any subset of
these words, with d_t restricted accordingly and the same absolute
error bound. Thus the error relative to X F(t) is
O((1+k−t)ρ^(k−t)), tending to zero even if k−t tends to infinity
arbitrarily slowly.

Compare [Weaver, paper 178, Theorems 1–3](https://rstation.ai/problems/collatz/papers/178).
I use the inverse-gain law and adapt the last-exit argument for
marks. The changes are to charge late arrivals to a short interval
of possible visitor clocks and to sum progression discrepancies
over record words instead of using a common ternary precision.
The estimate in Theorem 3 there has an extra polynomial in k and
a different exponential rate. The lower bound d_t ≫ F(t) from
that manuscript turns (1) into a relative estimate for the actual
survivor count. The proof of (1) below does not require that bound.

## Consequences

* **Exact clock.** The same error in (1) holds for H=t and for
  H=t<D, with their respective densities, 1≤t≤k. Thus using the
  paper lower bound in [meeting atoms](meeting-atoms.md), for
  some absolute A and all sufficiently large t≤k−A there are
  ≍ X F(t) first meetings at exactly t strictly before descent.
  This last conclusion depends on the bridge argument in that note.
* **No incoming deadline on the −17 family.** In
  [PR 211](https://github.com/AnarchoSystems/Collatz/pull/211)
  replace every polynomial visitor deadline by infinity. On
  X≤x<2X, x≡1 mod 3 and 2^t dividing x+17, the fraction with H>t
  tends to the same P>1/2 for t→∞ through multiples of 11 with
  t≤κ log₂ X, any fixed κ<1−θ. Indeed the late error in §2 below
  is o(X/2^t), even for a deadline of just floor(log₂(2X)).
  For the tiny extension past κ=0.05, §3 of PR 211 uses only
  κ<1−θ in the short-word and first N bit estimates. Use that
  elementary argument with a logarithmic deadline (so the number
  of clocks is O(log X)). The conditional joint conclusion of
  §5 there transfers as well. This does not exclude smaller
  visitors to **later** points of the same orbit.

## 1. Two word counts

For fair parities put S_j=A_j−αj with A_j the odd count. For
each fixed C≥0,

    Pr{min_{i≤j} S_i ≥ −C} ≪_C F(j).                               (2)

Here are details. Tilt to independent bits of probability α.
Under this centered walk, survival above −C for l steps costs
O((1+C)/√l), also for reflected increments. For C≤√l stop on
exiting [−C,√l]. The chance of upper exit is O((1+C)/√l) by
the zero mean and bounded overshoots, and expected exit time is
O((1+C)√l) by the square martingale. These identities follow
first at bounded stops and then by passage to the limit (exit
has a geometric tail on blocks at each fixed l). Larger C is
trivial. For S_j in [u,u+1) with u≥−C split into thirds.
Use survival on the first, reversed survival above −(C+u+1)
on the last (reversing and negating increments), and the binomial
point bound O(1/√j) in the middle conditional on the outer thirds.
This costs O_C((2+C+u)(1+j)^(−3/2)). The fair-to-tilted likelihood
is ρ^j ((1−α)/α)^S_j. Sum over unit bins from −C.

Consequently only O(2^j F(j)) words have all forward prefix gains
≥1, where gain means 3^A_i / 2^i. Also

    #{x≤X : 2 T^i x ≥ x for every i≤k} ≪ X F(k).                 (3)

For x>√X the product correction ∏(1+1/(3v)) over odd inputs v
through each prefix is exp(O(k/√X)) on this event. Thus (2)
applies with a fixed C. Each k-bit word occurs at most twice
by the parity bijection (adding 2^j flips bit j after j unchanged
bits). Smaller starts are absorbed since θ>1/2.

## 2. A short interval for potentially unbounded clocks

Call x protected if no smaller start reaches y=T^t x within k
steps. Then its own path stays ≥x through t, since any lower
value could start the remaining suffix. The event H>t implies
protection. Conversely any failure on a protected x yields a path
from some z<x to y, by appending the common tail. Take the last
state w<x on it and write s for the remaining length.

We have s>k and every state after w through s is ≥x. In particular
x≤2w and w is one of O(X F(k)) starts by (3). Set aside protected
x which never go below x/2 through k, at the same cost by (3).
Every remaining x has some t<i≤k with T^i x < x/2 ≤ w.
Thus at date s+i−t the visitor from w is strictly below w.

For any other such assignment to the same w with arrival clock r,
all steps 1 through r must stay strictly above w. Hence

    r < s + k−t.

Interchanging assignments bounds the whole span. Moreover a fixed
(w,s) gives at most one protected x, since if two reach the same
y at t the smaller violates protection of the larger. There are
at most k−t possibilities per w for the remaining x (none for
t=k). This proves the claimed O((1+k−t) X F(k)) bound on the
difference between protection and H>t, with any further filters.

**Lean scope.** In Collatz.VisitorClock, lastBelow and encode
construct the assignment, floor proves the two bounds on w,
span bounds the clocks and unique proves injectivity for a fixed
clock. The probability and counting arguments are on paper.

## 3. Ternary cylinders with a moving winner

Read inverse words from y using doubling or (2y−1)/3 when legal.
The latter letter counts as an odd inversion. A length-j word
with b odd inversions has gain g=3^b/2^j, legality on one class
mod 3^b, and ancestor

    (y−C)/g,       C = (1/3) Σ g_i,                                (4)

where the sum uses prefix gains immediately after odd inversions.
This follows by composition, each division fixing one more digit.
Legal paths at positive integer roots stay positive. Include the
empty word. Through length k maximize g, then C. This specifies
one word: equal gains force the same j,b, and at equal C the
sources coincide at any common positive legal root, so determinism
forces the same path. A winner beats every proper inverse prefix
in gain, since prefix gains cannot tie. Equivalently all nonempty
forward prefix gains exceed one. Thus by (2) only

    O(Σ_{j≤k} 2^j F(j)) = O(2^k F(k))                              (5)

record words need be considered.

For integer y>X^0.9 and large X this winner is exactly the unique
word giving the least physical ancestor through k. To see this,
every source is ≥(y+1)(2/3)^k−1 > X^0.3 by the one-step bound
on the state plus one. For a physical minimum z every intermediate
state is ≥z by suffix comparison. Its forward prefix gains are
therefore ≥exp(−k/(3z)). Thus C/g=O(k) by (4), dividing each
summand by the total gain. If the gain g of this minimum is
strictly below the maximum G, then

    y/g − y/G = (y/G)(G/g−1) ≫ X^0.3 (1+k)^(−B)

for an absolute B, since y/G is at least the corresponding
physical source. Here we use only the fixed-base linear forms
bound for nonzero integer combinations of log 2 and log 3 with
coefficients bounded by k ([Baker–Wüstholz, Theorem 5.2.3 in
these notes](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2)).
This gap exceeds the entire correction of the minimum, impossible.
Consequently the minimum maximizes gain, and at fixed gain it
must maximize C. This also excludes ties between different lengths.

For y≤X^0.9 the total cost is O(X^0.9) for fixed t, since there is
at most one protected start per target at that clock. This is
O(X F(k)). For larger y the protected starts are precisely the
winning words of length t with y≤gX+C. The observed word is the
reverse of the winner, with the parity of y supplying the next bit.

Let π be ternary Haar measure. Denote by W_k the winner there and
G_k its gain. For any allowed parity filter let B(w,e) be its
indicator on the reversed word w followed by bit e. The count of
protected starts is

    X ∫ G_k 1_{|W_k|=t} (B(W_k,0)+B(W_k,1))/2 dπ + O(X F(k)).     (6)

Indeed C≤(3/2)^b−1 by placing all odd inversions first, so dropping
C in the upper cut costs at most one point per winner class before
subdivision (bound changes on a winning subset by changes on the
word's whole legality class). Extend the count with ideal cuts
down to y=1 at cost O(X^0.9). Insert the record words by increasing
b. On each newly inserted cylinder the earlier winner is constant,
since earlier intersecting classes contain it. If replaced, remove
the old contribution there and add the new one. Each contribution
is a single interval 0<y≤gX on that class with a parity restriction,
or zero. CRT with 2 gives discrepancy O(1) from the corresponding
Haar term per update, including the initial empty word. Use (5).
This avoids paying for all residue classes at maximal precision.

## 4. Infinite tree and exact atoms

For length j the total gain-weighted Haar cost of all record words
is O(F(j)), because g·3^(−b)=2^(−j). Since record gain is ≥1,
almost surely there are only finitely many records. Write W,G
for the unrestricted winner and gain. Replacing W_k,G_k in (6)
costs O(X F(k)): on a change the new gain dominates the old, and
the sum of record costs beyond k is O(F(k)). Combined with §2
this gives (1), including existence of the stated densities by
holding t fixed. The Haar formula is (6) with W,G.

For H=t subtract successive tails. For H=t<D subtract H>t from
the event H>t−1 and D>t. Within H>t−1 the latter descent test
only needs the next step from y=T^(t−1)x. If y is odd it passes.
If y is even it passes precisely for gain >2 on the winning word
at length t−1, outside the already discarded small targets.
Indeed y=gx+C, C/g≤k on a record word and g cannot equal 2.
The same linear forms estimate separates g from 2 by more than
the O(k/x) uncertainty near that threshold. Hence this is also
an allowed word and next-bit filter to the required accuracy.

**Checks and scope.** For X=2^8,2^12,2^16, inserting each complete
orbit in increasing order of start until hitting a previously
inserted point (including the current path) and separately inserting
its first k+1 states gave 39, 344 and 3981 protected-but-missed pairs
(x,t) respectively over 0≤t≤k. Of these 8, 83 and 1316 dropped below
half by k. Using the first recorded visitor then its last state
below x gave maximum spans 0, 2 and 8, with no violations. These checks
exercise the encoding, not the limiting constants.

The clock argument needs only the one-step bound T(w)≤2w and
positivity, so the mirror also passes. For +5 the bound holds
for w≥5 and the exceptional small exits can be handled separately
for x>10. The argument does not exploit a distinction that would
exclude either a cycle minimum or the minimum of an escaping
component. Such a minimum can have H=∞ despite (1).
