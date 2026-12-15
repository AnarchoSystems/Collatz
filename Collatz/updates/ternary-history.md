# Recovering an odd predecessor from ternary digits in a height band

**Paper theorems (PR #164).** No Lean certificate and no effective rate in
(1). The submission's finite checks were not reproduced here.

If 3 does not divide the odd integer y, its inverse tree offers infinitely
many odd predecessors (2^g y − 1)/3. Can a fixed ternary window of y
identify the branch a long trajectory actually used, without knowing its
start?

## Statement

Let y_0,...,y_N be successive odd states with

    2^(g_i) y_i = 3 y_(i−1) + 1,   g_i ≥ 1,

and assume the N departing states are distinct. There are functions f_k
on residues mod 3^k, with positive integer values, such that for every
fixed B > 0

    lim_{k→∞} limsup_{N→∞} sup_{paths, A>0}
      #{1 ≤ i ≤ N : A ≤ y_i ≤ 2^B A, f_k(y_i mod 3^k) ≠ g_i} / N = 0.   (1)

The predictors are the same for all paths, scales A and widths B. They see
only the residue, not the band or the orbit. The statement has content in
bands holding a positive fraction of visits.

* **Cycles.** On a long primitive cycle the incoming exponent is predicted
  at almost all visits within a fixed factor of the minimum. Weighting each
  error by min(y)/y_i, the missed weight also tends to zero, because the
  omitted tail is bounded by 2^(−B).
* **Escape.** The conclusion applies in moving bands on long segments. A
  fixed band eventually contains no visits, and (1) does not force an escape
  to occupy any fixed-width moving band with positive density.

Prior frameworks (manuscripts, not replayed here): the stationary inverse
chains of rStation paper 127 (Weaver, §§2–3) give the coding and
fixed-total injectivity. rStation paper 150 (§4) uses entropy for absolutely
continuous inverse sources. Here the source may be singular, the gaps may
be dependent, and the target is the uncertainty of an **individual incoming
edge given its source**. A small number of length-n histories alone does
not settle this. No priority claim.

## 1. Counting histories

Logs and entropies are binary and λ = log 3. In inverse time a step is
3X' = 2^g X − 1 in the ternary integers. For labels g_0,...,g_(k−1) with
partial sums S_i, put c_0 = 0, c_(i+1) = 2^(g_i) c_i + 3^i and

    D = max_{0≤i≤k} (S_k − S_i − λ(k−i)).

A word compatible with the starting residue R satisfies

    c_k ≡ 2^(S_k) R mod 3^k,    0 < c_k ≤ k 3^k 2^D,

since the term added at step i contributes 3^i 2^(S_k − S_(i+1)). At fixed
total S_k, c_k determines the word: each c_i (i ≥ 1) is odd, so subtracting
3^(k−1) and taking the 2-adic valuation recovers the last label, and so on;
the first label follows from the total. For any random such word W with
finite mean total,

    H(W | R) ≤ (1 + 2/k) E D + 3 log(2k) + 4.                          (2)

Transmit S_k and d = ceil D. Each nonnegative integer Z has entropy
≤ log(2k) + E Z/k (compare with weights 2^(−j/k)). Use S_k ≤ λk + D, and
note that at most 1 + k 2^d values of c_k remain in the residue class.

## 2. Resampling and the height estimate

Take a random path of k inverse steps, recording at each date the residue
R_i mod 3^k, a real height U_i, the label g_i and an error e_i ≥ 0 with

    g_i − λ ≤ U_(i+1) − U_i + e_i.                                      (3)

For integer orbits U = log y (minus a per-path centering constant) and
e_i = log(1 + 1/(3 y_prev)).

**Resampling.** Draw each edge record (a_i, b_i, g_i, e_i, R_(i+1)) from
its original law conditional on the current residue, independently of the
past. One-edge marginals are preserved, heights at joins need not be, and
the congruence of §1 still holds by telescoping. By the chain rule

    H(W | R_0) ≥ Σ_{i<k} H(g_i | R_i).                                 (4)

**Height control.** Let φ_i(r) = E(U_i | R_i = r) and V = Σ_{i≤k} E U_i².
Split b_i − a_i into a potential difference φ_(i+1)(R_(i+1)) − φ_i(R_i), a
reverse martingale difference b_i − φ_(i+1)(R_(i+1)) (future records are
conditionally independent given R_(i+1)), and a forward martingale
difference −(a_i − φ_i(R_i)). Doob's L² inequality bounds the expected
maximal suffix sums by 2√V and 4√V, and the potential by 2√V. Hence
E D ≤ 8√V + Σ E e_i for the resampled word, and with (2), (4)

    Σ_{i<k} H(g_i | R_i) ≤ (1 + 2/k)(8√V + Σ E e_i) + 3 log(2k) + 4.   (5)

All quantities refer to the original path law.

**Empirical form.** Sample uniformly among the N − k + 1 inverse windows of
a path with 2k ≤ N. Every offset contains the same N − 2k + 2 central edges.
With σ the empirical standard deviation of the log heights,
V ≤ (k+1)(N+1)σ²/(N−k+1), and distinctness gives
Σ E e_i = O(k log(2N)/(N−k+1)). Since 1 − max p ≤ H(p), the empirical modal
predictor (which may depend on the sample) errs on central edges at rate

    O(σ/√k + log(2k)/k + log(2N)/N).

With bounded σ one may take k = floor(√(log N)), i.e. N^o(1) classes.

## 3. Stationary rigidity

Let a stationary edge law have finite heights a.s., with U' − U = g − λ,
3X' = 2^g X − 1, g ≥ 1 and X ternary. Then H(g | X) = 0. The negative part of
U' − U is ≤ λ − 1; clipping heights to [−M, M] shows the change is
integrable, E g = λ and H(g) < ∞. Use the clipped heights in (3) with e the
clipping discrepancy, divide (5) by k with V ≤ (k+1)M², and let k → ∞, then
M → ∞. So the ternary source determines the inverse branch a.s., and by
stationarity the whole inverse history, also for mixtures of ergodic
components.

## 4. One predictor for all bands

Fix B. Consider finite mixtures of uniform edge samples on paths of length
≥ L, with U = log(y/A), charging mistakes only for U ∈ [0, B].

* **Fixed mixture.** For each ε there are k, L admitting a depth-k predictor
  with charged error < ε. Otherwise take a weak limit (heights compactified
  by ±∞, labels by +∞, X in the compact ternary integers). Endpoint
  marginals agree up to 2/L, the correction vanishes in probability by
  distinctness, and inverse height changes are ≥ −1, so +∞ is absorbing and
  no mass flows between finite and infinite heights. On the finite part §3
  makes g a measurable function of X; approximate by finitely many ternary
  cylinders. The charged error event is closed, so the closed-set inequality
  for weak limits gives the contradiction.
* **Uniformity.** Finite minimax gives a randomized residue predictor with
  error ≤ ε for any finite set of samples. The constraints are closed in the
  compact product of laws on the positive integers with +∞ adjoined, so by
  finite intersection one randomized predictor serves all samples. Predict
  the label of probability > 1/2 if any, else 1; this at most doubles the
  error.
* Diagonalizing over widths j and tolerances 1/j proves (1).

## 5. A rate under a variance bound

For each k there is a path-independent p_k (possibly different from f_k)
whose error fraction over **all** N ≥ 4k edges is at most

    2k/N + C (1 + σ²)/√k                                               (6)

for an absolute C. Centering each path at its mean log height gives
V ≤ 2(k+1)Q, with Q the mixture mean of σ², and Σ E e_i = O(log(2k)). Each
offset dominates one half of the central-edge mixture, so (5) gives central
conditional entropy ≤ C₀(1+Q)/√k. Run the minimax of §4 with payoff equal
to central error minus the individual allowance C₀(1+σ²)/√k. The ends cost
2k/N. On a cycle, using all cyclic windows and σ over one lap removes the
2k/N term.

## Controls, scope and open question

* For a fixed odd translation b prime to 3, use X = y/b in the ternary
  integers; the edge equation is unchanged, and the real correction
  log(1 + b/(3 y_prev)) (positive part in (3)) still vanishes on long
  distinct samples. So the mirror and +5 pass, as does a fixed finite list
  of translations. Short repeated cycles violate distinctness. The argument
  does not use the +1 arithmetic and separates no map.
* Cycles versus escape: (1) constrains long cycles near the minimum and
  escapes only in occupied moving bands. It excludes neither.
* **Open.** Can the +1 arithmetic force a positive density of mutually
  incompatible incoming labels within common ternary classes on a long
  cycle or a frequently occupied escape band? Such a lower bound would
  conflict with (1). None is known. An effective rate in (1) without a
  log-height moment is also open.
* [Ternary entropy](ternary-entropy.md) (#172) removes the height band
  for stationary limits: H(g|X) ≤ E(G−λ)_+, the source dimension is
  h/λ < 1, and digits are equidistributed jointly with the aligned gaps.
* The submission reports exact checks of the offset bound, fixed-total
  injectivity and residue inversion for k ≤ 7, words on {1,2,3,4} and
  translations 1, −1, 5, 7, and checks of the resampling constraint and (4)
  on short orbits. These are consistency checks only.
