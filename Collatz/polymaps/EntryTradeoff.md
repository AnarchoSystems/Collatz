# How sparse can bounded-delay odd entry be?

**Paper theorem.** Let h ≥ 1 and L ≥ 0 be integers. An h-bit test is
a set U of binary words of length h, all starting with one. At each
position read the h bits starting **there**. Accept if they form a word
of U. From every stream starting with one we require acceptance at
some offset from 0 through L. The density among odd starts is
δ = |U|/2^(h−1). Write d(h,L) for its minimum and put w = L+1,
n = min(h,w). Then

    max(2/(w+1), 2(1−2^(−h))/h) ≤ d(h,L) ≤ min(1,204/n).

In particular h-bit memory allows linear worst delay at density O(1/h).
With much more memory than delay the leading constant is sharp:

    d(h,L) = (2+o(1))/w     if w → ∞ and h/w → ∞.

This is a constrained version of the
[universal hitting set problem of Zheng, Kingsford and Marçais](https://doi.org/10.1089/cmb.2020.0432).
Only words beginning with one may be selected, and only starts at a
one have a deadline. An infinite zero stream need never be hit.
The arguments below are self-contained. No priority claim is intended.

## Two lower bounds

Draw h+L independent fair bits conditional on the first bit being one.
The hit probability is δ at offset zero and δ/2 at each later offset.
The windows need not be independent. Their union has probability one,
so 1 ≤ δ(1+L/2). For the second bound take each nonzero h-bit word,
rotate it to start at a one and repeat. Some rotation must belong to U.
Each rotation class accounts for at most h words. Thus h|U| ≥ 2^h−1.
These arguments also cover h = 1 or L = 0, when every odd start must
be accepted immediately.

## A test with a different lookahead for each initial run

For n < 68 accept every one. Otherwise choose K maximal with
34·2^K ≤ n, so K ≥ 1 and n < 68·2^K. At a one do the following.

* Accept K initial ones immediately.
* Otherwise let k be the initial run length, 1 ≤ k < K.
  After the following zero, inspect 2(K−k) consecutive disjoint
  blocks, each of length 2^(k+3). Accept precisely if **none** of the
  blocks contains a zero followed by k+1 ones entirely inside it.
  Ignore patterns across block boundaries.

This uses only the window at the candidate position. A rejection
exhibits a new one with initial run at least k+1 at distance less than

    Bₖ = k+1 + 2(K−k)·2^(k+3).

The next test starts there. Rejected lengths strictly increase.
Both the lookahead and the number of shifts fit the allotted budgets:

    Σ_{1≤k<K} Bₖ ≤ 2^K + 16·2^K Σ_{j≥1} j/2^j = 33·2^K < n.

Indeed k+1 ≤ 2^k, and the geometric sum with weights j equals two.
The K-bit immediate test also fits. Thus a hit occurs by n−1 ≤ L.
The successive jumps only prove existence. No stateful search is
needed to recognize the set U at a given position.

**Counting.** In one block put m = 2^(k+2). Consider the first m
possible starts of the pattern of length k+2. They fit in 2m bits
even for k = 0. Each event has probability 1/m. Two overlapping
occurrences are impossible because the later zero would occupy a
one. Other pairs are independent. The first two inclusion-exclusion
terms bound the probability of at least one occurrence below by

    1 − binom(m,2)/m² ≥ 1/2.

Conditioning on the initial run and its ending zero leaves the blocks
independent. Given a one at the candidate, acceptance therefore has
probability at most

    2^(1−K) + Σ_{1≤k<K} 2^(−k) 4^(−(K−k)) ≤ 3·2^(−K) < 204/n.

The estimate includes K = 1 with an empty sum. The two lower bounds
and this upper bound have the same order uniformly in both parameters.

## Sharp constant when h/w grows without bound

The preceding construction supplies a fallback test V on w bits
with deadline w−1 and odd density at most 204/w. To reduce the
constant, arrange most hits at spacing w using rare future markers.
All probabilities in this section concern independent fair bits.

Let H = floor(h/2) and m = ceil(log₂(hw)/2). Use the marker consisting
of a zero followed by m−1 ones. Its probability p = 2^(−m) satisfies
wp → 0 and hp → ∞. Take parameters large enough that H ≥ 2w
and H+w+m ≤ h.

First allow both parities. At position i mark an event A if the
first marker starting at or after i begins at distance at most H
and that distance is divisible by w, including distance zero.
Its unconditional probability a satisfies

    a ≤ 1/w + p.

To see this, partition N positions according to the next marker,
using a final piece if there is no such marker inside the interval.
In each piece of length b at most b/w+1 positions qualify, because
they share a single congruence class. There are at most one plus
the number of marker starts inside. Take expectations, divide by N
and let N grow. The H cutoff can only remove positions.

**Moving hits to ones.** Accept a one if A holds there or at a
distance t from 1 through w−1 with all t intervening and terminal
bits zero, meaning bits 1 through t after the candidate. This uses
at most h bits. Write a₀ and a₁ for the unconditional probabilities
of A jointly with current bit zero and one respectively. Given a
one now, the cost at distance zero is 2a₁. For t ≥ 1 the t−1
prior zeros are independent of the event at t, so the cost is
2^(1−t)a₀. Summing bounds the odd density by 2a. If the first
marker starts at distance d ≤ H from the original one, A holds
at offset d mod w. The last one up to that offset is accepted,
within the deadline.

**Covering marker gaps.** Also accept a one when V accepts and
there is no marker beginning at offsets w through H−w from it.
The two tests use disjoint bits. If the original one sees no marker
beginning at distances 0 through H, the V hit within w−1 shifts
passes this additional condition. Count marker starts in
the additional test by Z. Then E[Z] = (H−2w+1)p. The variance is
at most E[Z] because overlapping starts have nonpositive covariance
and disjoint starts are independent. Hence Pr[Z = 0] ≤ 1/E[Z] by
the second-moment bound on deviations from the mean. This gives

    d(h,L) ≤ 2/w + 2p + 204/(w(H−2w+1)p)
           = 2/w + O(1/√(hw)).

Together with the lower bound this proves the sharp asymptotic.
The argument needs no logarithmic lower bound on h/w.

## Conditional application to residue maps

Consider T halving even inputs and sending odds to (3x+b)/2 for
b in {1,−1,5}. The h parities in time order identify x mod 2^h
bijectively. Adding 2^h preserves the first h bits and changes the
state at step i ≤ h by 2^(h−i) times an odd product. This flips the
next bit, proving the bijection by induction from the empty prefix.
Every finite word has a positive representative. Thus both lower
bounds apply to positive odd starts, and the tests above apply
unchanged to the shortcut, mirror and +5. The same reasoning works
whenever the finite parity maps are bijections on these residues.

Here are the hypotheses for using the code proposed in
[PR #135](https://github.com/AnarchoSystems/Collatz/pull/135).
Take h ≥ 3 and a fixed total positive-integer map F. Put
D = 2^(h−1), E(y) = 1+D(y−1). Require the following rules in order.

1. On x ≡ 1 mod D use G(E(y)) = E(F(y)).
2. On remaining accepted classes x = 2^h j+r, 0 < r < 2^h,
   put G(x) = 1+Dj.
3. Else follow T.

The code adds at most 2^(2−h) to odd entry density. Until first
entry the T windows are valid. Every positive x reaches the code
within v₂(x)+L+1 steps, counting the possible step from a selected
class. The actual fraction changed is bounded above by the entry
fraction. For these rules it is also at least δ−2^(2−h), since the
two noncode odd slopes 1/2 and 3/2 agree in value at most once per
accepted class. An entry lower bound alone would not prove this
for arbitrary modifications. Taking L = h−1 yields O(h) odd capture
time with O(1/h) odd changes. This improves the quadratic worst delay
of the specific longest-run test in [SparseCapture](SparseCapture.md) by changing
the test itself.

After the initial halvings every outside step is affine and adds
at most a constant number of bits. Thus an N-bit start reaches
the code with N+O(L+1) bits or fewer. Thereafter each source step
takes one step and the height is exactly E of the source height.
No outside state can repeat, and 1 is E(1). Decoding at first entry
therefore transfers all-start upper bounds for hitting 1, boundedness
and divergence with linear-space preprocessing for fixed parameters.
Encoding transfers hardness for these problems. Pure return outside
is impossible. The source period is preserved on the code.

If F has polynomial residue branches of degree at most two modulo M,
refining to 2^h M fixes every source class and makes its quotient
affine in the refined quotient. The degree bound survives. In
particular, under the [fixed quadratic paper construction](FIXED_SPACE.md)
this gives all three PSPACE-completeness conclusions with the shorter
capture bound. The entry test uses h bits even when the code needs
a finer modulus. Density controls neither coefficient distance nor
the number of branches. No hardness conclusion follows for the
unchanged classical map. These proofs are outside Lean.
