# Escaping components in a first-exit moment

**Paper proof with a [Lean core](../GainRay.lean).** Let T halve
evens and send odd x to (3x+1)/2. A path of k shortcuts with a odd
inputs has gain g=3^a/2^k. A component consists of starts whose
forward orbits meet, allowing different clocks. An escaping orbit
has distinct states and hence tends to infinity.

## Result

At integer cap X, run each start ≤X to its first value y>X, ignoring
those that repeat first. For each distinct exit y keep only the
largest gain G_X(y) among the paths to that exit. Set

    E_p(X) = Σ_y (G_X(y)/y)^p,              0.96 ≤ p ≤ 1.

There is an explicitly approximable constant b_p computed from finite
ternary residue tests (§3) such that

    E_p(X) = b_p X^(1−p) + Σ_{escaping components C} h_C^(−p) + o(1).   (1)

Here h_C is a corrected minimum (§1). If N is the least element of C,

    N ≤ h_C ≤ N + O(N^0.95).

The series converges. There is no density or passage input. Each
escaping component contributes once, irrespective of how many starts
eventually coalesce in it. The remainder after subtracting the first
term tends to zero iff every start is eventually periodic. At p<1
the leading term alone misses the entire escape signal.

For a test including cycles add to E_p(X) the sum of m^(−p) over
primitive cycles entirely in [1,X], counted once at their minima m.
After subtracting b_p X^(1−p), convergence to **one** even along a
single unbounded subsequence is equivalent to Collatz. The cycle
1,2 alone contributes one. The cycle sum converges by the same
no-drop count as in §2. There is no bound here showing the required
upper limit of one.

The issue is related to [Weaver 176 §5.1](https://rstation.ai/problems/collatz/papers/176),
where an exponent-two moment counts individual divergent odd starts,
and [Weaver 178](https://rstation.ai/problems/collatz/papers/178)
on largest inverse gains and meetings. Here the maximum is taken
over paths with a common **first exit**. The resulting constant term
is already finite at and slightly below exponent one. Compare
[meeting atoms](meeting-atoms.md) for the inverse coding, and
[PR 206](https://github.com/AnarchoSystems/Collatz/pull/206) for
relative residue bias under forward closure.

## 1. One optimal ray per escaping component, up to ties

Write g_j(x) for the gain through time j. Say x beats z if some
path from x to a common vertex has strictly greater gain than the
path from z. Call z optimal if nobody beats it, including itself.
This compares all positive ancestors, not just smaller visitors.

**An escaping component exists iff an optimal positive start exists.**
The following proof also identifies the numbers h_C in (1).

On an escape the limit

    h(x) = lim_j T^j(x)/g_j(x)
         = x ∏_{odd inputs u along the orbit} (1+1/(3u))

is finite. By the elementary distinct-segment count in
[logarithmic digits](logarithmic-digits.md), the number of states
≤Y is O(Y^0.95), so the sum of reciprocals above N is O(N^(−0.05))
by dyadic summation. The same estimate including N proves the
displayed bound on h_C=min_{x in C} h(x) by testing x=N. The
minimum exists since h(x)≥x. At a meeting the two h values times
their respective gains agree by taking the common tail. Thus x
beats z exactly when h(x)<h(z) in this component. Its minimizers
are precisely the optimal starts. If two such paths meet, their
gains are equal, forcing identical elapsed lengths and odd counts
by unique factorization. From that date they coincide.

Conversely, an eventual cycle lets the same start beat itself:
compare arrival before and after a lap, whose gain is strictly
below one by its positive additive correction. This proves the
equivalence. In particular every escape admits an optimal ray
beginning within O(N^0.95) above N. Every prefix of that ray must
have gain ≥1 by comparison with the empty path at its endpoint.

**Formal scope.** Collatz.GainRay.ray selects an optimal start
meeting a given distinct orbit under a supplied integer bound B
on its normalized heights. It proves this by transitivity and
finite selection among competitors below B. Theorems
optimal_distinct, tie and prefix_gain give the converse,
cross-multiplied tie identity and prefix restriction. The analytic
bound providing B and the rest of (1) are paper arguments.

## 2. Long first exits

Use k=floor(0.95 log₂ X) and define E_{p,k} by restricting the
maximum to paths of length ≤k, with zero for an empty list.
Select the least source in case of a tie for the full maximum.
Every selected source x has **all** prefix gains ≥1: otherwise
starting later on its path improves the gain. This includes the
whole prefix since the last step exits and has gain 3/2.
No source wins at two exits.

For m≥1, at most 2^(θm) binary words of length m have gain ≥1,
where θ=H₂(1/log₂ 3)<0.95, by the binomial entropy bound. Each
word fixes one class modulo 2^m (adding 2^j toggles parity j and
leaves earlier parities unchanged). Thus in [2^m,2^(m+1)) at
most 2^(θm) starts pass the m-step gain test. This also bounds
the count of cycle minima in the octave up to a constant: a
minimum cannot drop through m steps and the correction to the
log gain is at most O(m/2^m), changing the odd threshold by O(1).

Assign each nonzero difference between full and restricted exit
terms to its selected source x. This costs at most x^(−p), since
y≥gx, and requires length >k. For x≤2^k the preceding octave
bounds give a summable majorant independent of X, with the
singleton x=1 allowed separately. For x>2^k use k bits and
complete periods on each octave. The total is

    O((1+log X) X^(1−p) 2^((θ−1)k)) = o(1).

For a fixed source the assigned difference vanishes eventually
if its orbit is bounded. In an escaping component let z be the
least minimizer of h. Any fixed source in the component exits
together with z for all sufficiently large caps, since the finite
paths up to their meeting fit. No competitor, even one depending
on X, can beat z at the exit by optimality. Eventually no smaller
source can tie by the choice of z. The full term there tends to
h_C^(−p), while the restricted term is at most ((3/2)^k/X)^p=o(1).
Dominated convergence gives

    E_p(X) − E_{p,k}(X) → Σ_C h_C^(−p).                            (2)

This form needs no evaluation of the background constant. It gives
a test on finite graphs with no subtraction of approximated real
constants. There is no effective onset for the convergence in (2).

## 3. Short first exits

Read inverse words from y using the letters y↦2y and
y↦(2y−1)/3, the latter legal at residue 2 mod 3. A word with a
odd inversions fixes one class modulo 3^a for its legality,
by successive division. At a legal positive root all states stay
positive. For prefix i the ancestor is

    (y−C_i)/g_i,        C_i = (1/3) Σ_{odd inversions j≤i} g_j,

where g_i counts gain in that prefix in inverse reading order.
Require the first inverse letter odd. Keep only words whose final
gain g is a running maximum, including the empty gain 1: a prefix
beating the word is already an eligible competitor whenever the
word fits. For each such word w set d_w=min_{1≤i≤|w|} g_i.
Its actual interval of eligible roots is

    X < y ≤ min_i (X g_i + C_i),

with i starting at one. Replace the upper endpoint by X d_w.

For u>1 and ternary Haar root r let M_k(u,r) be the largest g
among retained legal words of length 1 through k with d_w≥u,
or zero if none. Put

    b_{p,k} = ∫_1^(3/2) E_r[M_k(u,r)^p] du/u^p,
    b_p = lim_k b_{p,k}.

This is a finite residue calculation at each k. One has

    0 ≤ b_p − b_{p,k} ≤ Σ_{j>k} 2^((θ−1)j).

Indeed the increment from a word costs at most 3^(−a)g^p ≤ 2^(−j)
since g≥1 and p≤1, and apply the word count. In particular b_p>0
by the single odd inversion.

For completeness the comparison in the growing window is

    E_{p,k}(X) = X^(1−p) b_{p,k} + O((1+k)2^k X^(−p)).             (3)

First, the change in each upper endpoint is ≤kg/3 by the running
maximum condition. In its residue class this affects ≤1+kg/(3·3^a)
integers. Bound a change of maximum by the sum of the changed
terms. The cost is O((1+k) X^(−p) Σ_w g^p). At length j the sum
of g^p over retained words is at most the sum of g over all words,
which is 2^j by the binomial theorem.

Second, after the replacement integrate the indicators g^p≥s over
s>0 to form the maximum. At fixed s take the union of the eligible
residue cylinders with intervals (X,Xd_w]. Process by increasing a.
Earlier intersecting classes contain the new one, so only one interval
(possibly empty) remains to add in the new class. Counting it with
weight y^(−p) differs from its integral times 3^(−a) by O(X^(−p))
by the unit discrepancy of an arithmetic progression and partial
summation. This integral is exactly its contribution using Haar
averaging. Integrating the error in s costs O(X^(−p) Σ_w g^p).
This proves (3). Its error and X^(1−p)(b_p−b_{p,k}) both tend to
zero for the chosen k. Combine with (2).

**Checks and scope.** For k=1,...,12 and X=1,...,129,200,401,701
the exact eligible intervals before replacement and the running
maximum filter reproduced the full dictionary of restricted exit
gains from direct iteration (1,584 pairs, rational arithmetic).
These finite tests do not establish the asymptotics. On the mirror
map the sign of the correction reverses and a cycle can have gain
above one, so the self-comparison in §1 fails. The positive +5
map still has contracting laps and the argument with rescaled
corrections detects escape separately from extra cycles. Neither
type of counterexample is excluded here.
