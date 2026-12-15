# Permanent reach-one words along ten powers of three (PR #204)

**Conditional paper result.** It depends on manuscript inputs, listed
below as open. The finite prefix certificate (§5) does not use them.
There is no Lean. The full certificate replay reported by the submission
was **not run here**. One sample trajectory was checked here (§5).

T(x) = x/2 for even x and (3x+1)/2 for odd x. Let b be a binary label on
the positive integers with b(Tx) = b(x) for all large x and natural
density ρ of ones. The main example is b = 1 when x reaches 1. Put
d = 2 − log₂3 and L = √(2d/π)·ρ(1−ρ).

## 1. Statement

For each nonconstant binary word w of length 10 there is a constant
K(w) = K(w̄) > 0, independent of b, such that

    √(log₂X)/X · #{odd v ∈ [X,2X), 3∤v : (b(3^i v))_{i<10} = w}
        → L·K(w)/3.                                                  (1)

For reach-one, the density inputs of paper 355 give 0 < ρ < 1 if
Collatz fails. So if **any one** of the 1022 nonconstant words occurs
only o(X/√log X) times, even along a subsequence of octaves, Collatz
follows. In particular it suffices to forbid one such word. There is no
uniform onset relative to the least counterexample. The words concern
permanent outcomes, not parity words.

**Link to #203.** For the length-3 word 011 on (v,3v,9v),
K(011) = H(2,0)/2 ≥ 1. This counts failures of R(3v) ∧ R(9v) ⇒ R(v) from
[simultaneous-descents](simultaneous-descents.md) over all odd units.
It says nothing about the filtered list there, and the (5,7) case has
different slope ratios.

## 2. Setting and inputs (open)

Take a fixed family z_i = 3^(h_i) x + c_i, with h_i ≥ 0 and c_i ∈ ℤ, and
let x be Haar-distributed on ℤ₂. At time n let A_i be h_i plus the number
of odd steps so far. Arms i and j are *fused* when they have equal A and
equal endpoint. On a cell x = r + 2^n u the endpoint is e_i + 3^(A_i)u, so
fusion persists on the whole cell. Each arm receives a fresh fair parity
bit at every step, so differences of counts are martingales.

* **(P) Ordered pair law.** Lean Assurance Lab, rStation paper 355,
  C1358 (manuscript). For arms y and 3^h y + c, with y = 3^g t + c₀ and
  t ∈ [X,2X), each ordered disagreement has limit L·H(h,c) under the
  normalization of (1). H is the limiting expected absolute count gap,
  and H ≥ h. The fixed-pair Haar survival bound is O(1/√n).
* **(S) Count-order sector.** Leen, *Late synchronization and the
  geometry of Collatz families*, §4 (Zenodo preprint). If consecutive
  sorted gaps p, q are strictly ordered, then no count tie occurs in the
  next n steps with probability ≤ Cpq/n. The product of adjacent gaps,
  killed at a tie, is a supermartingale. This applies at shifted counts
  because the conditional slopes are exactly 3^A.
* **(U) Uniform pair fusion.** rStation paper 13, eq. (1) (manuscript).
  From a count tie with endpoint difference a, the probability of no
  fusion within t further steps is O(√((1+log(1+|a|))/(1+t))). It applies
  at stopping times.
* **(ρ)** If Collatz fails, the reach-one indicator has a density
  ρ ∈ (0,1) (attributed to paper 355).

## 3. Order of magnitude from (P) and §5 alone

Fix a cut and its certified prefix. Restrict to one unit class mod 3,
giving x = r + 3·2^n t. On this progression the two classes are affine
arms with slopes 3^(A_i+1) and unequal exponents. By (P), both ordered
outcomes have positive leading coefficient when 0 < ρ < 1. This is the
lower bound. Disagreement of any separated pair gives the upper bound.
The criterion therefore does not need §4. That section gives the exact
coefficients and the symmetry K(w) = K(w̄).

## 4. Exact coefficients

**Third-class loss.** Let F(n) be the probability of three distinct
counted classes at time n. Let G(n) be the product of the two sorted
gaps, set to 0 at a tie. Then

    sup_n E G(n) < ∞,     F(n) = O(1/n).                             (2)

Sketch, on [m,2m]. Off probability O(m^−10), binomial tails make all gaps
O(√(m log m)). Write endpoints as 3^(A_i)x/2^t + B_i(t). Then E√|B| is
bounded because (1+√3)/(2√2) < 1, so at ties the x-terms cancel and
endpoint differences are poly(m). Before the first tie, use (S). After
it, (U) makes the expected gap of the tied pair O(log m). This gives

    E G(u) ≤ E G(m) + C√m (log m)^(3/2) F(m) + O(m^−8),   m ≤ u ≤ 2m,
    F(4m) ≤ C E G(m)/m + C F(m)√(log m/m) + O(m^−10).

Start from F = O(m^(−1/2)). One pass gives E G = O((log m)^(5/2)) and
F = O((log m)^(5/2)/m). A second pass makes the dyadic increments of E G
summable.

**Capacity.** For a pair with D = A_j − A_i,

    0 ≤ H_ij − E|D(n)| = O(log n/√n).                                (3)

Proof: stop at the first zero (optional stopping), then apply (U), and
sum dyadically. For a nonconstant pattern w, sum 2^(−n) times the
suffix pair capacity over prefixes of length n that have exactly two
classes, matching the partition of w. Call this K_n(w). It is
nondecreasing, because fusion has zero capacity and suffix capacities
average to the initial capacity. It is bounded by the capacity of any
separated pair. By (2), (3) and Jensen, the residual capacity on
prefixes with three or more classes is O(log n/√n).

**Transfer.** Put x = 3^g t + c₀. On each prefix cell t = 2^n u + r, apply
(P) to the two class representatives, which are affine in u. One class
contributes nothing. Two classes give L·K_n in total. More classes
contribute at most L times the residual capacity. Letting n → ∞ gives
L·K(w), with no uniformity in (P) assumed.

**Powers family.** Use g = 1 and c₀ = 1, 2 to count units. Even units are
removed, and b(2v) = b(v) eventually, which gives the factor 1/3. For
three arms, the cuts separating i and j have capacities summing to H_ij.
So the cut isolating arm 0 has weight (H₀₁ + H₀₂ − H₁₂)/2. Invariance of
Haar measure under ×3 gives H₀₁ = H₁₂ = H(1,0), and hence K(011) = H(2,0)/2.

## 5. Finite positivity certificate (reported)

It suffices to find, for each of the 511 unordered cuts of the ten arms
3^i x, a prefix with exactly two classes and unequal counts between
them. Its suffix capacity is then ≥ 1, so K ≥ 2^(−115) for prefix
length ≤ 115. Equality of endpoint and shifted count at an integer x
after n steps persists on the whole class x mod 2^n.

The submission generates 64-bit-pair odd samples x from a fixed
xorshift linear recurrence, applied once per listed index. It iterates
the ten arms exactly for up to 115 steps, with the count of arm i
starting at i. It records the first cut that has exactly two
(count, endpoint) classes and two distinct counts. The reported result
is that the samples realize all 511 cuts (even masks 2..1022). This
replay was **not run here**. The sample list is in the PR.

Checked here: x = 29 after five steps gives (endpoint, count) pairs
(26,3), (74,4), (74,4) for the arms 29, 87, 261.

## Scope

* **Cycles and escape.** Both are covered through (ρ), and neither is
  excluded. No word is shown to be rare.
* **Mirror and +5.** Not tested by the submission. §§3–4 use only the
  affine pair structure and the labels, so a separation would have to
  come from (ρ) or (P).
* **Open.** Inputs (P), (S), (U) and (ρ). The certificate replay. A
  sub-X/√log X bound for any single word.
