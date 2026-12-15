# First exits above a cap from small starts (PR #208)

**Paper proof.** The first estimate is effective. The second uses the
ineffective onset of [interval-compression](interval-compression.md)
(#189). The application to the ordinary height law is conditional on a
manuscript asymptotic (open input, below). No Lean. Checked here: the
numerical inequalities marked (✓). The submission's finite comparisons
were **not reproduced**.

T is the shortcut map, λ = log₂3, α = 1/λ, θ = H₂(α) = 0.949955…,
ρ = 0.947, s = −H₂'(α) = 0.77358… and r = s/λ.

## Statement

Let X ≥ M ≥ 1 and D = X/M. Let F count distinct first exits y > X, with
y/X in an interval I ⊂ (1,3/2] or I = (1,∞), from positive starts ≤ M at
arbitrary times. The inverse letters are doubling (gain 1/2) and
y ↦ (2y−1)/3 when legal (gain 3/2). For a ternary Haar root let P(t,D) be
the probability of the union of legal nonempty reverse words whose gain
is ≥ t at every nonempty prefix and ≥ Dt at the end. Put
L(D,I) = ∫_I P(t,D) dt. Uniformly,

    F = X·L(D,I) + O(M^θ),
    F = X·L(D,I) + O(M^ρ)        if D ≥ M^0.048 (ineffective).       (1)

The same holds if the source cutoff is applied to the corrected cost y/g
(g the total gain), since y/g ≥ start.

**Application (conditional).** Weaver (rStation discussion 128, Theorem 1
and Haar asymptotic (4); manuscript) gives a limiting count of ordinary
exits in (uH,vH] from starts ≤ H^(1−β), normalized by H^(1−2β). With (1)
this extends to 0 < β < (1−ρ)/(2−ρ) = 0.050332… (✓), from 0.047659…
= (1−θ)/(2−θ) (✓). Ordinary exits are twice shortcut exits at X = H/2. The
first inverse letter is odd with legality mass 1/3, so t ∈ (1,3/2] gives
barrier 2t/3 and target 2Dt/3 in (4). Then D²P(t,D) → (3κ/4)B(2t/3)/t².
Domination uses P(t,D) ≤ (Dt)^(−2), by summing first-hitting words of Dt.
The proof of (1) does not use the renewal asymptotic.

## 1. Short paths

Let n be the least even integer ≥ log₂M and m = n/2. An inverse word of
length j with a odd letters fixes one class mod 3^a, and its ancestor is
(y−R)/g with g = 3^a/2^j and 0 ≤ R ≤ (3/2)^a − 1. For j ≤ n the admissible y
form an interval bounded by min over prefixes of Xg_i + R_i and by
Mg + R. Dropping all R costs O(1) per word, and only g ≥ D/2 matters.
Processing by increasing a, earlier classes contain later ones, and all
intervals share the lower cut. So the union differs from X times the Haar
integral by O(1) per word. Weighting words by Bernoulli(α), the number of
length-j words with g ≥ D/2 is O(2^(θj)D^(−r)). Words longer than n carry
Haar mass 3^(−a) = 2^(−j)/g. Both errors total O(M^θ D^(−r)).

## 2. Late exits

For a missed exit, choose the last source ≤ M before the exit. For
corrected cost, choose instead the source with maximal path gain. In
either case every prefix log gain through n steps is ≥ −O(1), using
∏(1+1/(3v)) in the source case. The first n parities determine the
source (Terras bijection). This gives the O(M^θ) term.

Now take D ≥ M^0.048 and exit date j > n. If j ≤ 1.06n, the gain at n is
≥ (0.048 − 0.06(λ−1))n − O(1), and the Bernoulli bound gives exponent
θ − r(0.048 − 0.06(λ−1)) < 0.944 (✓). For later dates, group by the odd
counts A_m, A_n and l = min(j−n, m). Let Z be the next m parities after
date n, and e = (A_n − αn)/n. The needed input is

    H(Z) ≤ mθ + sen + O(1).                                         (2)

For l = m this follows from the prefix bound at 3m and the entropy
tangent at α. For l < m the m − l bits after the exit are unconstrained,
but the first l bits contain ≥ αl + (0.048α − e)n − O(1) ones. This gives
H(Z) ≤ mθ + sen + (m−l)(1−θ) − 0.048rn + O(1), and the excess is negative
because 0.44(1−θ) < 0.048r (✓). **The exit height pays for the unobserved
suffix.** The remaining steps of interval-compression §§2–4 use only the
prefix bounds and (2). With the same notation (k_U, k_V ≥ 5.76(·)², i, d),
subtracting 5.75d leaves a right side ≤ 5.75d + 0.38²/(11·5.76) +
0.545²/(19·5.76) + o(1), against a left side > 0.02332. So d > 0.003 (✓),
with uniform slack over polynomially many groups.

## 3. Minimum-source moment and escape

For I = (1,∞) and each distinct exit y, let a_y be the least source
reaching y as a first exit. For θ < p < 2,

    Σ_y a_y^(−p) = c_p X^(1−p) + Σ_C N_C^(−p) + o(1),
    c_p = p ∫₀^∞ D^(p−1) L(D,I) dD,                                  (3)

where C runs over escaping components (orbits meeting at any dates) and
N_C is the least integer of C. Proof: integrate the discrepancy in (1)
against pM^(−p−1)dM. It is dominated by O(M^θ) for M ≥ 1 and O(M²/X)
below. For fixed M the model tends to 0, and the count tends to the
number of escaping components with minimum ≤ M (bounded orbits stay
below the cap; meeting paths meet before exiting).

**Criterion.** For 1 < p < 2, boundedness of X^(p−1)Σ_y a_y^(−p) excludes
escape. Boundedness for some such p is equivalent to a uniform ceiling
sup_j T^j(x) ≤ Kx^A. Forward: take X as half a record height. Backward:
the count vanishes for M < (X/K)^(1/A), and the error is bounded when
p−1 ≤ (1−θ)/(A−1). For A ≥ 1.1, θ can be replaced by ρ by splitting at
M = X^(1/1.048).

## Scope

* **Cycles.** Bounded orbits do not contribute to (3). Nothing is said
  about them.
* **Escape.** Enters only through Σ_C N_C^(−p). A single escaping
  component is compatible with (1). The missing estimate is control of
  rare exits from very small sources.
* **Mirror and +5.** The short-path and late-entropy steps hold with
  bounded correction factors for the source count. A negative correction
  need not make corrected cost dominate the source. No sign separation.
* **Open.** Weaver's asymptotic (4) for the application. The onset of
  the ρ estimate. Any bound forcing (3) to stay bounded.
