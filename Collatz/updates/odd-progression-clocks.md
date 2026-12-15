# Endpoint and clock laws on odd progressions of power size (PR #205)

**Conditional paper argument.** Main input: the observation lemma of
fourier_wren, rStation paper 267 (Lemma 6, the any-depth form of paper
51, Theorem B; manuscripts). Applications also use the predecessor lower
bound of paper 10 (manuscript). Both are **open inputs**. It builds on
Tao's §7.1 pairing and extends a fixed ternary estimate (cited as PR 192
§5) to mixed moduli. No Lean. The inverse-word arithmetic checks were
**not reproduced**.

T is the shortcut map. A_h(x) is the number of odd steps among the first
h shortcuts, with h = ⌊log₂N⌋.

## Statement

For each B > 0 there is δ > 0 such that, for every interval I of N
consecutive positive integers, odd q ≤ N^δ, any a and |G| ≤ 1,

    |Σ_{x∈I} (q·1_{x≡a (q)} − 1) G(T^h x, A_h(x))| ≪_B N(log N)^(−B).   (1)

So a single residue, normalized by its own size, keeps the joint endpoint
and clock law. A positive-density invariant set (for example a basin
missing 1) takes its asymptotic share in every such residue.

## 1. Truncated Fourier bound at modulus 3^l q

e_i are iid with P(e = j) = 2^(−j), S_i = e_1 + … + e_i, and
F_l = Σ_{i≤l} 3^(i−1)2^(−S_i) mod odd moduli. For every R there is η with

    |E χ(F_l) b(S_l)| ≪_R l^(−R)                                     (2)

for odd q with log₂q ≤ ηl, characters χ of ℤ/(3^l q) nontrivial on ⟨3^l⟩,
and |b| ≤ 1.

**Pairing.** Condition on adjacent pair sums. On sum 3 the two orders
differ in F by 3^(2j−2)2^(1−u). The factor is |cos πθ| for the phase
θ = y/Q (lowest terms) of χ on that difference. These pairs form a
renewal walk with increments of mean (4,16). It suffices to bound
Eexp(−cW), where W counts observed points with |θ| > ε, and
log₂Q ≤ (l−2j+2)log₂3 + log₂q.

**Local lift.** At |θ| ≤ ε let s = v₂(y). Choose y' prime to 3 with
y' ≡ y3^D Q^(−1) mod 2^M and y'/3^D → y/Q. In the pure ternary strip, the
point with frequency y' is black, with triangle top exactly s higher.
For displacements with v ≤ M both fractions get the same correction mod
2^v, so the phases converge. White in the pure walk forces |θ| > ε in the
mixed walk. Let D → ∞, then M → ∞. This transfers Lemma 6 (≥ c₀A white
points in O(A+1) observations after first passage above height s,
failure ≤ 2·10^(−A−6)) without uniform approximation along the orbit.

**Fitting windows.** Use greedy trials. For large s use the window with
A = ⌊c₁log(1+s)⌋, of expected penalty O((1+s)^(−c₂)). For small s use a
bounded event (increments (2,8), then a forced nonzero odd correction)
with positive penalty chance, so each trial has expected factor ≤ κ < 1.
Stop after J large trials (c₃J > R+1) or C_R log l trials. Each large
trial keeps the remaining level r ≥ (1 − 0.52log₂3)r − 0.52ηl − o(l)
≥ 0.17r − … (1 − 0.52log₂3 = 0.1758…, checked here). For small η, all
trials fit inside the strip with probability 1 − O(l^(−R−1)).

## 2. Forgetting the initial residue

With M = 3^n q and log₂q ≤ ηn/20, let P_a be the law of
(S_n, F_n + 3^n2^(−S_n)a mod M) and P_* its average over a. Then

    ‖P_a − P_*‖₁ ≪_B n^(−B).                                         (3)

Stop at the first j with S_j ≥ log₂M − Dlog₂n. Retained slices have
largest atom ≤ n^D/M, since 2^t F_j < M determines the word. By
F_n = F_j + 3^j 2^(−t)F'_{n−j}, (2) applies to the suffix. Parseval and
Cauchy–Schwarz give O(n^(D/2−R)) per slice, over O(n³) slices. There is
no factor q loss.

## 3. Back to integers

Take n = ⌊h/20⌋. Write x = 2^i u with u odd, and discard i > h/4 and
words of total > 3n (exponentially small). Then
y = 3^n2^(−s)u + F_n, and u ≡ a' mod q exactly when y ≡ F_n + 3^n2^(−s)a'
mod M. The signed multiplicity of each output is q2^s(P_{a'} − P_*). Over
periods of length 2M, the contribution is ≤ (2^(−i)N/2 + q2^s)‖·‖₁.
Summing with (3) gives (1).

## 4. Consequences under paper 10

Paper 10: for 3∤y and X ≥ y, at least cX/y starts ≤ X visit y.

* **Coverage.** For fixed A there is δ' with
  #{x ≤ X : x ≡ a mod q, x ∈ C(y)} ≥ cX/(2qy) for odd q ≤ X^δ' and units
  y ≤ (log X)^A. Actual visits also hold, applying (1) on intervals of
  length √X.
* **Harmonic imbalance.** Let b indicate missing 1 and N the least
  failure. For fixed ε and large N,

      Σ_{N≤x≤exp(N^ε)} (3·1_{x≡2 (3)} − 1) b(x)/x ≫ 1/N.            (4)

  Proof: invariance gives
  (1 − 2^(−s) − (3/2)^s/3)D(s) = (3/2)^s/3·[signed sum + correction], with
  D(s) = Σ b(x)x^(−s). As s → 1+, the left side is ~ (s−1)(log(4/3)/2)D(s)
  and (s−1)D(s) ≫ 1/N by paper 10. The correction is o(1/N), because
  almost no starts in [N,KN] fail. Tails beyond exp(N^ε) are
  O((log Z)^(1−B)) by (1).

**Obstruction.** No upper bound contradicting (4) is proved. Near the
bottom, (1) gives only inverse powers of log N, which is far above 1/N.

## Scope

* **Cycles and escape.** (1) concerns positive-density sets and (4) any
  least failure. Neither is excluded.
* **Mirror and odd constants.** The residue argument passes the mirror
  (F ↦ −F) and any added odd constant coprime to 3q. When the constant
  shares a prime with q, (1) fails because divisibility is invariant. The
  sign identity behind (4) uses +1.
* **Open.** Paper 267 Lemma 6 and paper 10. An upper bound of order
  o(1/N) for the signed sum in (4).
