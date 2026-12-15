# How often can a short fraction predict a Collatz orbit?

**Paper theorems. No drift, growth-rate or ergodicity assumption.**
Let T halve even inputs and send odd x to (3x+1)/2. Write x_t for
the state, h_t=log₂ x_t, λ=log₂ 3, β=λ−1, and O for the number of
odd inputs in N steps. Consider prefixes of one escape, or least
laps of nontrivial cycles as the minimum tends to infinity.

Here are two instances.

* At an **odd** date try to match the next floor(h_t) shortcut
  parities by starting T on a rational u/d with odd d>0. If
  max(|u|,d) ≤ x_t^(1/10), the upper fraction of successful
  dates among odd dates is at most β/(4λ) < 0.0923.
* At **any** date try instead to match the low floor(log₃ x_t)
  ternary digits by a rational with the same size bound and with
  denominator prime to 3. The upper fraction of successes among all
  dates is at most β/4 < 0.1463. On cycles this improves to β/(4λ).

The fraction may be chosen anew each time. With integer predictors
of magnitude at most x_t^(1/2−ε), either success fraction tends
to zero. This last assertion includes negative integers.

The question comes from [PR 183](https://github.com/AnarchoSystems/Collatz/pull/183),
where a locally flat log height was assumed. The new argument uses
two observations at a time. Different normalized values require a
deep intervening drop or a large difference in heights. Equal
normalized values consume divisibility at the other prime. The
same divisibility must be deducted from the cost of the comparison
between groups. This deduction is important for the constants.

## General bound

Fix a prime p and parameters

    0 < θ ≤ 1,   0 ≤ B ≤ A < 1,
    e = 1−θ+2B,   r = e+A < 1/2,   f = e/(1−2A).

At time t call a reduced u/d admissible if

    1 ≤ d ≤ x_t^B,    |u| ≤ x_t^A,
    p^floor(θ h_t / log₂ p) divides d x_t − u.

Fixed multiplicative constants on the height bounds are harmless.
The last test forces p not to divide d at large heights. For p=2
it is equivalent to agreement on floor(θ h_t) parity bits since
each common step lowers the valuation of the difference by one.
For odd p this is a residue test only.

Let J count dates with at least one admissible fraction, counting
only odd dates when p=2. Then

    λ J ≤ f β O + o(N)    for p=2,
      J ≤ f β O + o(N)    for odd p.                            (1)

Here O ≥ (N−h_0−o(N))/λ on escape by the log identity, and
O/N tends to 1/λ on the cycles by closure. This gives the examples.
More generally the proportion of odd dates admitting an integer
predictor for floor(θ h_t) bits of magnitude at most x_t^A is at
most (β/λ)(1−θ)/(1−2A) + o(1) if θ>1/2+A.

## 1. Groups in a window

First take O(n) consecutive steps, all log heights between c n and
C n for fixed positive c,C and n tending to infinity. Reset time
to zero and write

    a_t = odd count before t,   M_t = 2^t/3^a_t.

For each counted date choose one witness and put

    w_t=d_t x_t−u_t,     X_t=M_t w_t/d_t.

These numbers are positive at sufficiently large heights. The product
of log corrections gives log₂ M_t=h_0−h_t+o(1), uniformly. Also
M_t x_t increases by M_t/3 on odd steps and stays constant otherwise.

Group consecutive entries of the **list of counted dates** with
the same rational X, even if uncounted dates intervene. In a group
write i,j for first and last dates, k for a date of maximum log
height H among its entries. Define its cost in steps by

    b = λ(a_j−a_i)  for p=2,     b = j−i  for odd p.

The group contains at most 1+b/λ counted dates for p=2, or 1+b
for odd p. With S the prime set {2,3,p}, let R(v) remove the
primes of S from a positive integer v. For a positive reduced
fraction X write P(X) for the product of R of numerator and
denominator. All logs below are binary.

The key simultaneous estimates are

    b ≤ eH + O(1),
    log P(X) + log max(1,|u_k|/d_k) ≤ rH − b + O(1).             (2)

Indeed log w_t ≤ (1+B)h_t+O(1). For p=2, equality of X_i,X_j
gives

    v₃(w_j) ≥ a_j−a_i − v₃(d_i).

The factor at 2 in w_j saves at least θ h_j−1 more bits. Hence
log R(w_j) ≤ (1−θ+B)h_j + B h_i − b + O(1).
For odd p use instead

    v₂(w_i) ≥ j−i − v₂(d_j).

The p-part of w_i then gives
log R(w_i) ≤ (1−θ+B)h_i + B h_j − b + O_p(1).
This includes p=3. In both cases the nonnegative left side gives
the first bound of (2). The reduced numerator outside S is the
same at every representative since M_t is an S-unit and w_t is
coprime to d_t. Thus P(X) equals that same rough numerator times
R(d_k). Finally R(d_k) max(1,|u_k|/d_k) ≤ max(d_k,|u_k|).
This proves (2) without charging the denominator at the peak twice.

The finite divisibility statements are formalized in
[ValleyPredictors.lean](../ValleyPredictors.lean). In particular
the binary product R(w_j) 2^k 3^(a_j−a_i) divides d_i w_j for
the tested precision k. At odd p the product R(w_i) p^k 2^(j−i)
divides d_j w_i. The Lean hypotheses start from equality of
normalized errors in cross-multiplied form and the stated
coprimalities and divisibilities.

## 2. Comparing different groups

For adjacent groups with peaks at k,l and data (H,b,X),(H',b',Y),
let m be the minimum log height from k through l. Then

    m ≤ r(H+H') − b − b' + o(n).                               (3)

Here is the arithmetic input spelled out. For positive rationals
X,Y as above their quotient Y/X=s/t in lowest terms has height
at most 2^O(n). Both X and Y equal x_0(1+o(1)), since the additive
terms and the chosen rational centers are exponentially small
relative to the heights where they are evaluated. If X≠Y, then

    |1−Y/X| P(Y/X) ≥ 2^(−o(n)).                                (4)

Otherwise a subsequence saves a fixed exponential factor. Use the
[p-adic Subspace Theorem, Schlickewei, Evertse notes §1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
on primitive (s,t) with forms s−t,t at infinity and s,t at each
prime of S. Their product of local absolute values is
|1−Y/X| P(Y/X) t/s. The theorem forces a fixed ratio on a further
subsequence, impossible since the ratios tend to one but differ
from one. This proves the uniform, ineffective estimate (4).

By the increment formula,

    |1−Y/X| ≤ O(n+1) 2^(−m) max(1,|u_k|/d_k,|u_l|/d_l).

Since P(Y/X) ≤ P(X)P(Y), applying both lines of (2) as needed gives
(3). This uses no linear independence of a long list of observations.

## 3. Counting height increases

There are only boundedly many groups in the window. Indeed (3)
forces a drop from the higher of two adjacent peaks to the intervening
minimum of at least (1−2r)c n−o(n), measured in either direction.
The disjoint intervals between consecutive peaks together have
variation O(n).

Write U for the sum of peak heights and W for the sum of group
costs b. Let V be the sum of positive log increments in the window.
The first peak costs at most h_0 plus the preceding rises. Each
next peak costs at most its preceding minimum plus the rises from
there to that peak. Thus by (3), using rH−b ≥ −O(1) at the ends,

    U ≤ h_0 + V + 2rU − 2W + o(n),
    W ≤ eU + O(1).

For e>0 substitute U ≥ (W−O(1))/e into the first inequality after
moving 2rU to the left. This gives

    W ≤ f (h_0 + V) + o(n).                                    (5)

For e=0 this follows directly. The number of groups costs O(1)
additional dates. The subtraction of both b terms in (3) is what
replaces a denominator 1−2r by 1−2A.

## 4. Joining windows and the role of drift

Use high tails on escape. Partition time by the clock whose step
at t is 1/h_t, with bins of fixed width Q>1 and a uniform random
offset, as in [local repeats](local-repeats.md). The log heights
change by at most one per step, so |ln(h_(t+1)/h_t)| ≤ 2/h_t
on high tails. Within each bin they stay within a fixed factor of
the initial log height n and there are O_Q(n) steps. The expected
sum of initial log heights is ≤ h_start+2N/Q: a new bin begins
with probability ≤1/(Q h_(t−1)) at date t. This also handles
partial first and last bins.

For cycles repeat laps enough times to make h_start negligible.
Apply (5) with fixed Q. The o(n) errors sum to o(N) after taking
expectations, by uniformity on high windows. On escape an arbitrarily
high fixed initial cutoff can be used before taking N to infinity.
Since V ≤ β O + o(N), letting Q grow proves (1).

In fact β O in (1) can be replaced for each fixed integer d≥1 by

    Σ_{t<N} max(0, (1/d) Σ_{i=0}^{d−1} (λ [x_(t+i) odd] − 1)).

For a partial interval, summing the sliding means in place of
the original increments costs O(d) at its ends plus the negligible
log corrections. Use this on the boundedly many rises selected in
the proof of (5), which have disjoint interiors. The extra cost is
o(n) per bin for fixed d,Q. Along a convergent empirical parity
law, divide by N and then let d grow. By the ergodic theorem the
replacement per step tends to the expectation of (λp_*−1)_+,
where p_* is the component odd frequency. Thus the bound diagnoses
positive local drift even if the global drift is zero.

## Scope and checks

The proof applies unchanged on high positive orbits of the mirror
and +5 after multiplying the additive increment by the translation
and using absolute values. It cannot itself force descent. In
particular, estimates on the frequency of good predictors do not
supply any such predictors.

Local exact arithmetic tests used 1500 sampled paths with translations
+1, −1 and +5. Transporting rational centers by the actual affine
branches tested 180000 identities for the factors outside S and
43500 pairs of valuation inequalities. Another 6000 comparisons
checked the primitive product identity and quotient inequality.
These checks do not verify the asymptotic argument in Lean.

An open question is whether a high proportion of odd steps can
itself produce enough short predictors to violate (1).
