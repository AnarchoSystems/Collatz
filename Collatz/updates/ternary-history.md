# Recovering an odd predecessor from ternary digits in a height band

15 December 2026. **Paper theorems.** In the inverse tree of an odd
integer y there are infinitely many candidate exponents g giving
an odd predecessor (2^g y − 1)/3 when 3 does not divide y. Can a
small ternary window identify the branch actually used by a long
trajectory, without access to its starting point?

## A uniform prediction theorem

Use successive odd states y_0,...,y_N, with

    2^g_i y_i = 3 y_(i−1) + 1,   g_i ≥ 1.

There are functions f_k on residues modulo 3^k with values in the
positive integers such that, for each fixed B > 0,

    lim_{k→∞} limsup_{N→∞} sup_{paths, A>0}
      #{1 ≤ i ≤ N : A ≤ y_i ≤ 2^B A,
                    f_k(y_i mod 3^k) ≠ g_i} / N = 0.             (1)

Here the N departing states are distinct. The same predictors work
for all paths, scales A and widths B. The denominator is N. The
assertion has content in a band containing a positive fraction
of visits. It is an existence result with no effective rate in (1).

In particular, on hypothetical long primitive cycles this predicts
the predecessor exponent at almost all visits within a fixed factor
of the minimum, up to o(N) exceptions in the indicated double limit.
The missed weight with each error charged min(y)/y_i also tends to
zero, by bounding the omitted tail by 2^(−B). On an escape the same
conclusion applies in moving bands on arbitrary long segments.
A fixed band on an escape eventually sees no visits.

The only input given to f_k is the residue. The predictor does
not know the height band or even which integer orbit is sampled.
For an explicit entropy estimate with a logarithmic height moment,
see (5) below. That estimate also allows k growing with N.

The stationary inverse chains of
[Weaver, paper 127, §§2–3](https://rstation.ai/problems/collatz/papers/127)
supply the coding framework, including injectivity at fixed total.
[Paper 150, §4](https://rstation.ai/problems/collatz/papers/150)
uses entropy to constrain the cost of absolutely continuous inverse
sources. Here the source may be singular, the original gaps may
have arbitrary dependencies and we ask about uncertainty of the
**individual incoming edge given its source**. A small number of
possible length-n histories alone would not settle this question.
The proof resamples edges, controlling the resulting height error
in both time directions.

## 1. Counting histories

Logs and entropies are binary. Write λ = log 3. Use inverse time,
so a step takes X to X' with 3 X' = 2^g X − 1 in the ternary
integers. For k steps g_0,...,g_(k−1), let S_i be the sum of the
first i labels. Starting from c_0 = 0 set

    c_(i+1) = 2^g_i c_i + 3^i,
    D = max_{0≤i≤k} (S_k − S_i − λ(k−i)).

A word compatible with the starting residue R satisfies

    c_k ≡ 2^S_k R mod 3^k,     0 < c_k ≤ k 3^k 2^D.

Indeed the term added at i contributes 3^i 2^(S_k−S_(i+1)).
At fixed total S_k, c_k determines the word. Each c_i for i≥1
is odd, so stripping 3^(k−1) by subtraction and taking the binary
valuation recovers the last label for k≥2, and so on. The first
label follows from the total.

For any random such word W with finite mean total,

    H(W | R) ≤ (1+2/k) E D + 3 log(2k) + 4.                    (2)

To see this, transmit S_k and d = ceil D. For either nonnegative
integer Z its entropy is at most log(2k) + E Z/k by comparison
with probabilities proportional to 2^(−j/k) on j≥0
(the normalizer is ≤ 2k). Use S_k ≤ λk + D. At most 1+k 2^d
choices of c_k remain in the indicated residue. Taking logs and
using d ≤ D+1 gives (2).

## 2. Resampling and the height estimate

Consider a random path of k inverse steps. At each date i record
the residue R_i modulo 3^k, a real height U_i, and the outgoing
label g_i when i<k. Allow a nonnegative error e_i with

    g_i − λ ≤ U_(i+1) − U_i + e_i.                              (3)

For integer orbits take U = log y minus any common centering
constant along each sampled path, and e_i = log(1+1/(3y_prev))
where y_prev is the predecessor reached in inverse time.

Start with R_0 distributed as given. At each i, independently of
earlier records conditional on the current residue, draw the whole
edge record (a_i,b_i,g_i,e_i,R_(i+1)) from its original conditional
law, where a_i,b_i are the two U values on that edge. This preserves
every one-edge marginal by induction. It need not preserve heights
at joins. Every sampled word still satisfies the congruence of §1
by telescoping the edge identities modulo 3^k. Also

    H(W | R_0) ≥ ∑_{i<k} H(g_i | R_i)                           (4)

by the chain rule, since conditioning additionally on R_i gives
the stated edge law.

Write φ_i(r) = E(U_i | R_i=r) and V = ∑_{i=0}^k E U_i²,
initially finite. Split each height change into

    b_i − a_i = φ_(i+1)(R_(i+1)) − φ_i(R_i)
               + [b_i − φ_(i+1)(R_(i+1))] − [a_i − φ_i(R_i)].

The last brackets are forward martingale differences. The first
brackets after the potential difference are reverse martingale
differences, since the future edge records are conditionally
independent of this edge given R_(i+1). The sums of second moments
in either list are ≤ V. The expected maximum absolute suffix sum
of the reverse differences is ≤ 2√V by
[Doob's L² inequality, Theorem 4.7.1](https://users.jyu.fi/~geiss/lectures/processes-discrete-time.pdf#page=83).
For the forward differences it is ≤ 4√V by subtracting prefix
sums. The potential contributes at most 2√V in expectation
by bounding a maximum by the Euclidean norm. Thus

    E D ≤ 8√V + ∑ E e_i.

Here D belongs to the resampled word. Combining (2) and (4) gives

    ∑ H(g_i | R_i) ≤ (1+2/k)(8√V + ∑ E e_i) + 3 log(2k) + 4.   (5)

All quantities in (5) concern the original path distribution.

For example, sample uniformly among N−k+1 inverse windows on a
path of N edges, 2k≤N. At each offset the sample contains the
same central N−2k+2 edges (remove k−1 at each end). By concavity,
each conditional entropy in (5) dominates the central empirical
conditional entropy times (N−2k+2)/(N−k+1). With σ the empirical
standard deviation of the N+1 log heights, centering at their
mean gives V ≤ (k+1)(N+1)σ²/(N−k+1). Distinct departures give
∑ E e_i = O(k log(2N)/(N−k+1)) by the harmonic sum. Hence for
k→∞ with k=o(N) the empirical modal predictor on the central
edges has error

    O(σ/√k + log(2k)/k + log(2N)/N).

Indeed 1−max p ≤ −log max p ≤ H(p). This last predictor may
depend on the sample. In particular with bounded σ it can use
k = floor(√(log N)), hence only N^o(1) residue classes.

## 3. Stationary rigidity without a height moment

Suppose a stationary law on edges has finite real heights almost
surely, with

    U' − U = g − λ,     3X' = 2^g X − 1,

and g a positive integer. Here X is ternary. A stationary edge
law means the initial and final (X,U) marginals agree. It can
always be extended to paths by sampling the conditional outgoing
edge given (X,U) repeatedly. Then

    H(g | X) = 0.

Indeed the negative part of U'−U is bounded by λ−1. Clip heights
to [−M,M]. The positive and negative parts of the clipped change
increase to those of the full change and have equal expectations.
Thus the change is integrable, E g = λ, and H(g) is finite. For
the clipped heights in (3) take e to be the absolute difference
between full and clipped changes. Its expectation tends to zero
by domination. Divide (5) by k, use V ≤ (k+1)M², take k to
infinity first and then M to infinity. This proves the assertion
since H(g | X) ≤ H(g | X mod 3^k).

Consequently for this law the ternary source specifies the actual
inverse branch almost surely. Iteration specifies the whole inverse
history by stationarity. This works also for mixtures, without a
separate choice of branch for each ergodic component.

## 4. One predictor for all the bands

Fix B. First allow any finite mixture of samples, each uniformly
choosing one inverse edge on a path of length at least L, with a
specified A for that path. Set U = log(y/A), and let X be the
integer y viewed in the ternary integers. Charge mistakes only
when U lies in [0,B]. We claim that for every ε>0 there exist
k,L such that every such mixture admits a predictor at depth k
with charged error < ε.

Otherwise take counterexample mixtures with k=L going to infinity.
Compactify U by both infinities and the labels by +∞. Pass to
a weak limit of the two endpoints and the label, keeping X in
the compact ternary integers. Endpoint marginals agree in the
limit by telescoping, with discrepancy ≤ 2/L on tests bounded by
one. The correction log(1+1/(3y_prev)) vanishes in probability
by distinctness, uniformly in the mixture. The inverse height
change is bounded below by −1. Hence +∞ is absorbing, and −∞
cannot be entered from outside. Equality of marginals shows
there is no flow between finite and infinite heights in either
direction.

On the part with both heights finite the label is finite by
the height identity and vanishing correction. Both identities
of §3 hold there by continuity at finite coordinates. Restrict
to that part and normalize if it has positive mass. Section 3
shows g is a measurable function of X there. Thus for any η>0
some finite-depth predictor misses mass < η on this entire finite
part. This follows by truncating the label range and approximating
the finitely many decision sets by unions of ternary cylinders.
For zero finite mass any constant prediction suffices.

For that fixed predictor the charged error event is closed,
since [0,B] is closed and the prediction uses finitely many
clopen cylinders and finite labels. Its limiting upper probability
is at most η by the closed-set inequality for weak convergence.
The predictor is available at every greater depth, a contradiction
for η < ε. In fact the same argument works along any sequence
with both k and L tending to infinity.

To remove dependence on the mixture, for a finite set of samples
consider the game between a predictor and a choice of sample.
Only finitely many labels occur in these samples. Finite minimax
gives a randomized predictor with error ≤ ε on each. Keep just
the marginal prediction probabilities for each residue. Across
all samples the constraints are closed in the compact product
of probability laws on the positive integers with +∞ adjoined,
because any one sample uses only finite labels. The finite
intersection property gives one randomized predictor for all
samples. Predict the unique finite label with probability > 1/2
when present and 1 otherwise. A deterministic mistake costs at
least 1/2 in randomized error, giving a uniform bound 2ε.

Finally choose increasing depths and length cutoffs for widths j
and tolerances 1/j, using the last attained depth's predictor
until the next depth. This proves (1).

## 5. A rate for a single predictor under a moment bound

For each k there is also a predictor p_k, independent of the path,
whose fraction of errors on **all** N edges is bounded for N ≥ 4k by

    2k/N + C (1+σ²)/√k,                                       (6)

with an absolute constant C. These predictors may differ from
those in (1). For a cycle one may remove the 2k/N term by using
all cyclic windows, counting σ over one lap with no repeated endpoint.

Indeed choose any finite mixture of paths satisfying N ≥ 4k.
Center each path at its own mean log height and take a uniform
k-window within the chosen path. Write Q for the mixture mean
of σ². Then V ≤ 2(k+1)Q. The harmonic sum estimate gives
∑ E e_i = O(log(2k)), uniformly in N ≥ 4k. At every offset,
the joint law of (R_i,g_i) dominates
one half of the same mixture of uniform central edge samples,
since the central fraction within each offset sample is ≥ 1/2.
Hence (5) bounds the conditional entropy on that common mixture by

    O(√(Q/k) + log(2k)/k) ≤ C₀ (1+Q)/√k.

A modal rule therefore has mixture mean central error at most
C₀ (1+Q)/√k. Use the same minimax and compactness argument as
in §4, with payoff equal to central error **minus** the individual
allowance C₀ (1+σ²)/√k. Every finite mixture has minimum payoff
≤ 0. Rounding doubles the allowance, and the discarded ends cost
at most 2k/N. For cyclic windows each offset already has the
uniform edge distribution and the same proof applies.

## Controls, tests and remaining question

For any fixed odd translation b coprime to 3, replace X by y/b
in the ternary integers. The edge equation is unchanged. For
positive trajectories the real correction is log(1+b/(3y_prev)).
Use its positive part in (3). For fixed b the signed correction
still vanishes in probability on long distinct samples, and the
inverse height changes have a common lower bound. This includes
the mirror and +5. The same compactness argument even allows
a fixed finite list of translations in the mixtures with this
normalization. A repeated small cycle need not have vanishing
correction and is outside the distinctness hypothesis.

Finite checks used b in {1,−1,5,7}. For k=1 through 7 and all
words on {1,2,3,4}, 87376 word/translation cases passed the
offset bound, fixed-total injectivity test and residue inversion.
For each odd start 1 through 99, 40 odd transitions and k=1
through 6, exact rational resampling of all length-k windows
gave 1200 tests with 15930 nonzero (initial residue, word,
final residue) entries in total. Each satisfied the modular
constraint. Floating evaluations of (4) and the upper bound
on E D passed with tolerance 10^(−9). These are consistency
checks only.

The argument leaves open a concrete conflict test. Can the
ordinary +1 arithmetic force a positive density of mutually
incompatible incoming labels within common ternary classes on
a hypothetical long cycle or a frequently occupied escape band?
No such lower bound is proved here. Nor does (1) require an
escape to spend positive density in any fixed-width moving band.
