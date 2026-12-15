# How often must a short cycle visit 7 modulo 8?

**Paper argument with exact finite calculations.** Use the shortcut T
and call a visit to 7 modulo 8 a mark. Write K for a least period,
q for its odd count, m for its least state and d for its mark count.
Assuming the computational inputs below, every nontrivial positive
cycle satisfies

    0 < Λ = K ln 2 − q ln 3 < 1.44 × 10^(−26) + (2449/m + 10^(−33)) d.        (1)

Consequently

* **No marks** implies q ≥ 164993969007900904515659663.
* **q < 1643749725074** implies d > 751000 by (1), strengthened to
  **d > 27000000** with the additional half-height scan below.

The first cutoff is over 94 times the odd-count bound in
[rStation 186, Theorem 3](https://rstation.ai/problems/collatz/papers/186).
The improvements come from varying the observation time independently
at each height cutoff, imposing the floor at every prefix, and charging
the low portions of marked cycles separately. This does not exclude
all cycles or force marks at arbitrarily large periods.

## Inputs and scope

1. The first-event computation of [rStation 186, Theorem 1](https://rstation.ai/problems/collatz/papers/186)
   at F = 2^129. From every positive x below F, within 185 steps
   there is a visit to 1, a mark, or strict descent below x.
2. [Bařina's verification](https://link.springer.com/article/10.1007/s11227-025-07337-0)
   gives m ≥ 2^71 for nontrivial cycles. This is used for the marked
   case only.

These external computations have not been replayed here. In particular
the first one is a preprint input and does not establish convergence for all starts below F.
The counts below were computed separately, without Lean certification.

On a mark-free cycle m ≥ F by input 1 at the minimum. The same holds
for a divergent orbit avoiding marks by applying it at the least state.
For marked cycles use the following partition.

## Low portions of the lap

Cut the lap immediately after each mark. In each piece remove the
suffix from its first state below F through its final mark inclusive.
If there is no such state, just remove the mark. The remaining set G
lies above or at F. There are at most d transitions from G to its
complement. For a mark-free orbit use the entire orbit as G.

Each removed portion has reciprocal sum at most 9794/m. Here is a
finite calculation giving the constant. Start at its first low state
x and follow until the mark or first strict descent, whichever comes
first, charging a tie as a mark. If a descent comes first restart
there. Each block has length at most 185 up to its stopping state.
The mark is included only in the final block.

Put a_i = ceil(i log₃ 2), equivalently the least nonnegative integer
a with 3^a ≥ 2^i, and put

    P_j = Σ_{0≤i<j} 2^i / 3^(a_i).

Before a stopping event the actual prefix multiplier is at least one.
Indeed every k ≤ 185 with 3^a < 2^k has 3^a/2^k < 0.991. The maximum
is 3^94/2^149 by integer comparison. The multiplicative correction to
the nominal slope over any such segment is at most
(1+1/(3m))^185 < 1/(1−2^(−60)), by m ≥ 2^71. Hence any multiplier
below one implies actual descent. So up to but excluding the stopping
state the sum is at most P_j/x for a block of length j. At a descent
the final odd count must equal a_(j−1), since only an even move can
lower the height, and 3^a_(j−1) < 2^j. For endpoint y,

    1/y − 1/x ≥ [ (1−2^(−60)) 2^j / 3^(a_(j−1)) − 1 ] / x.

For j=1,...,185 take the ratio of P_j to the bracket whenever
3^a_(j−1) < 2^j. Its maximum is at j=149 and lies between 9679
and 9680. Also P_185 < 113. Both checks use just the displayed
rational sums. Thus descent blocks cost at most 9680/m by telescoping
and the final block including the mark at most 114/m. A singleton
mark satisfies the same bound.

## Counting the remaining states

Let C(B) count x in G with x < B. For F ≤ A < B and k ≥ 1,
at most kd sources have a first exit from G within k steps by
injectivity. Of the rest, at most C(A) have endpoint below A.
Each other source has a word of length k without 111, because
three successive odd inputs start exactly at a mark.

For k ≤ 168, the actual multiplier of each prefix j with a odd
moves is strictly below

    (1+1/Z) 3^a / 2^j,      Z=2^110,

by the floor F throughout and (1+1/(3F))^168 < 1+1/Z.
Keep only words satisfying at every prefix

    B (Z+1) 3^a > F Z 2^j.                                      (2)

For total odd count a the start must be at least

    L(a,k,A) = max(F, 1 + floor(A Z 2^k / ((Z+1) 3^a))).

Each word specifies one residue modulo 2^k, since a shared parity
step lowers the 2-adic valuation of a difference by one. Thus

    C(B) ≤ C(A) + kd + W(B,A,k),
    W = Σ_a n(B,k,a) max(0, ceil((B−L(a,k,A))/2^k)),             (3)

where n counts the retained words. In particular the k in this
comparison need not equal the bit length of B.

Use grid points B_i = (16 + i mod 16) 2^(125+floor(i/16)),
0 ≤ i ≤ 496, from F to 2^160. Set c_0=0 and use the exact recurrence

    c_i = min [c_j + W(B_i,B_j,k)]
    max(0,i−16) ≤ j < i,
    bitlength(B_i)−10 ≤ k ≤ bitlength(B_i)+7.

Here bitlength(b)=1+floor(log₂ b). Induction in (3) gives
C(B_i) ≤ c_i + 168 i d. Summation by parts with decreasing weights
1/B_(i−1) gives

    (1/4) Σ_{x in G, x<2^160} 1/x
      ≤ Σ_{i=1}^{496} (c_i−c_(i−1))/(4 B_(i−1)) + 496·168 d/(4F)
      < 1.434 × 10^(−26) + 496·168 d/(4F).

This uses upper bounds on cumulative counts, so it remains valid
even if a tabulated difference is negative.

Reproduction details. For each B_i start a table with one empty
word at (a,l)=(0,0), l being the trailing run of ones. At each step
append 0 to (a,0), and if l<2 append 1 to (a+1,l+1), accumulating
multiplicities at the new indices. Delete entries failing (2) at the
new length. Summing over l gives n. A second calculation used the
terminal decomposition into a shorter word followed by 0 and r ones,
0 ≤ r ≤ 2. In that recurrence apply (2) immediately after the final
zero as well as at the endpoint, with all-one base words of lengths
0,1,2. All finite cost and reciprocal sums can use integer fractions.

| i | c_i |
|---:|---:|
|16|6845512879146|
|80|223831377411642|
|160|1161414524871667|
|320|14308780889089730|
|496|213258740169419720|

Both calculations gave 1.433936421928086 × 10^(−26) to shown
precision for the main sum.

## Tail estimate

For k ≥ 161 use A=2^(k−1), B=2^k and clock k. For a surviving
source x<B the negative start x−2^k follows the same word and stays
negative. Its endpoint is T^k(x)−3^a. Thus 3^a>A for every path
counted at the high endpoint. This is the shell estimate of
[rStation 186, Lemma 8](https://rstation.ai/problems/collatz/papers/186),
with kd extra possible exits. Put

    N_k = Σ_{3^a>2^(k−1), 0≤a≤k} [z^a](1+z+z²)^(k−a+1).

There are k−a+1 gaps for the ones around the zeros. Hence the
contribution to one quarter of the reciprocal sum is at most
Σ_{k≥161} (N_k+kd)/2^(k+1). The N_k terms through 240 sum to
less than 1.1 × 10^(−30) by the displayed coefficients (equivalently
sum binom(e,r) binom(e−r,a−2r) for e=k−a+1 gaps and r double gaps).

For larger k, the sum of 64^a over all words without 111 is at most
14·18^k. The initial weights are 1,65,4225 and the recurrence has
coefficients 1,64,4096 by terminal decomposition. Also a>5(k−1)/8
for contributing words since 3^5<2^8. As 9/64^(5/8)<7/10, the
remaining N_k sum with weights 2^(−k−1) is at most
14·64·(7/10)^241·4 < 10^(−32). The total exit error from grid
and tail is below 10^(−33) d.

## From reciprocal sums to periods

Let H be the full reciprocal sum on a lap and O its odd part.
Permutation gives H ≤ 2(H−O)+(2/3)O, so O ≤ 3H/4. Multiplication
around the lap gives 0 < Λ = Σ_{odd x} ln(1+1/(3x)) ≤ O/3 ≤ H/4.
Adding the low contribution 9794 d/(4m) and the separate exit error
proves (1). For d>0 the coefficient of d is less than 2450/2^71.

For reproducibility use the two rows below, each giving upper and
lower neighbours U=(u,v), L=(l,s) of log₂3 in that order.

| u | v | l | s | lower bound for Λ(U) |
|---:|---:|---:|---:|---:|
|256004315466458212152377694|161520739670482129581002297|5504938256213345873657899|3473229337418774934657366|1.4509 × 10^(−26)|
|1411629234715|890638885193|1193652440098|753110839881|7.796 × 10^(−13)|

Both have us−lv=1 and Λ(L)<0. The sign and size checks follow
by enclosing ln 2 and ln 3 using respectively b=3 and b=2 in
Σ_{j=0}^{119} 2/((2j+1)b^(2j+1)), with upper error 3/b^241.
For q>0 and Λ>0, the integral coefficient of U in (K,q) is
positive. If q<v+s the coefficient of L is therefore nonpositive,
so Λ ≥ Λ(U). Apply row one for d=0. For row two the necessary
mark count exceeds (7.796 × 10^(−13) − 1.44 × 10^(−26))2^71/2450,
which is above 751000.

## Stronger marked bound from a separate half-height scan

Put M=2^71 and D=2^82. For every M ≤ x < D, within 126 steps
there is a mark or a value ≤ x/2. This finite claim uses the following
exhaustive calculation. At a node of depth k, x is the least
nonnegative representative, y=T^k(x), p=3^(odd count) and r counts
trailing ones. Start with (k,x,y,p,r)=(0,0,0,1,0).

    if r=3 or 2p ≤ 2^k: return
    if k<82:
        for b in {0,1}:
            z = y + b p
            u = x + b 2^k
            if z even: visit(k+1,u,z/2,p,0)
            else: visit(k+1,u,(3z+1)/2,3p,r+1)
        return
    if x<M: return
    count this leaf
    if r=2 and y odd: return
    if r=1 and y mod 4=3: return
    while y mod 8 differs from 7 and 2y>x:
        y=T(y)
        k=k+1
    record k

The child formula follows from the affine slope on each residue.
Three ones give a mark, including the two boundary tests at depth 82.
The slope cutoff implies actual halving for these starts. Equality
is possible only at the first even step from an even start (k=1).
For strict inequality use the same integer comparison through 185
at length k−1 and correction estimate as above.

Two traversals, one splitting by source bit as shown and one by next
parity and continuing the trailing run counter through replay (dating
a completed triple three steps back), gave 172876808 counted leaves
and maximum 126. A witness is x=4263210880444433100147193 with
T^126(x)=2469087522760774709572015, a mark. Unsigned 128-bit
arithmetic suffices. Through depth 82 at most 55 ones occur before
pruning a child, or at most 56 including that child. During replay
each odd triple-free stretch of three steps has slope at most 9/8
and additive term below 3, with at most two final extra odd steps.
Equivalently the calculation can use arbitrary precision.

Repartition each removed portion. While the block starts at x ≥ D
use the previous first-descent procedure. All descent endpoints in
this phase are ≥ D/2, by the last even step. Thus these descent
blocks together cost ≤ 9680·2/D < 10/M. A final mark block here
costs ≤ 113/D + 1/M.

Once x<D use successive blocks ending at a mark or halving, giving
priority to a mark. At any preterminal prefix i the odd count is
at least b_i, the least nonnegative b with 2·3^b > 2^i, by the
slope cutoff. Hence each halving block excluding endpoint y costs

    (Σ_{i=0}^{125} 2^i/3^(b_i))/x < 154/x ≤ 154(1/y − 1/x).

The finite sum is between 153 and 154. Telescoping costs ≤ 154/M.
The final block including its mark has at most 127 states. Each
consecutive pair costs at most 5/(3M), since an odd step increases
by at least a factor 3/2 and an even step halves. This gives ≤ 106/M.
Thus either way each removed portion costs < 270/M. Including the
grid and tail exit error gives

    Λ < 1.44 × 10^(−26) + (68/M) d.

Row two now forces d > 27000000 if q < 1643749725074.

## Escape and controls

For a divergent trajectory with no marks the same grid and tail
analysis applies with d=0 by forward injectivity. Its full reciprocal
sum is below 5.76 × 10^(−26). The lap identity is unavailable.
The bounds do not decide whether such a trajectory exists.

Three successive odds for the mirror single out 1 modulo 8,
and the lap correction changes sign. For +5 three odds single out 3 modulo 8.
The +5 orbit of 1 cycles through 4 and 2, never visiting 7. Neither
the first-event computation nor the positive-cycle floor can simply
be imported for those maps.

An open question is whether increasing the parity horizon while
retaining exact residue restrictions on the possible sources can
improve the exponent of the shell count, beyond changing constants.
