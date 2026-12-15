# Rational predictors of parity windows under local zero drift

**Paper theorems (PR #183), ineffective.** No Lean. The submission's
arithmetic checks were not reproduced here. They covered the product
identity on 750 coordinate systems, the valuation rule through 3063 steps
for +1, −1 and +5, and 38650 substring congruences.

T is the shortcut map. Put x_t = T^t(x), h_t = log₂ x_t, λ = log₂ 3 and
α = 1/λ. For a finite prime set S ∋ 2, 3, let [w]_S be the S-part of
|w| for w ≠ 0.

## Hypothesis (local flatness)

Take prefixes of an escape, or least laps of cycles whose minimum tends
to infinity. Assume the empirical parity laws converge on finite words to
a stationary law whose bit has time average α almost surely. Ergodic
limits of mean α qualify, and so do mixtures of components of mean α.
Only the consequence in §3 is used. A limiting odd frequency α alone
does **not** imply it.

## Statements

Outside o(N) of the N dates, for fixed parameters:

1. **Rational predictors.** Starting T at u/d with d > 0 odd and matching
   the next floor(θ h_t) parity bits (0 < θ ≤ 1) requires
   log₂ max(|u|, d) ≥ (max_{K≥2} (Kθ−1)/K² − ε) h_t. At θ = 1 this is
   (1/4 − ε) h_t. Integer predictors, including negative ones, need
   (θ − ε) h_t. So the low bits of x_t have high rational (2-adic)
   approximation complexity in the sense of Klapper–Goresky.
2. **Periodic substrings.** In every fixed base b ≥ 2, no substring of
   length ≥ ε h_t of the actual numeral has period ≤ c(b,ε) h_t. In
   particular digit runs have length o(h_t).
3. **Periodic parity prefixes.** The first floor(ε h_t) parities have
   no period ≤ c(ε) h_t. Periods and words may vary with the date.

These hold at any height, including super-polynomial ones in N.
Compared with [periodic-mass](periodic-mass.md) (#169), the rational
denominators may change from date to date. The result complements
[signed-density](signed-density.md): large total weight allows long
constant substrings, but this note excludes them under flatness, without
using that note's external input.

## 1. Local bound at fixed primes

Fix 0 ≤ B ≤ A < 1, K ≥ 2 and C_K(A,B) = (K−1)A + (K²−K+1)B. Take
windows of O(n) steps with all log heights n + o(n). In each, take K
dates t_1 < … < t_K, each at least 4n after the previous one, and reduced
fractions u_i/d_i with 0 < d_i ≤ 2^(Bn+o(n)) and |u_i| ≤ 2^(An+o(n)). Then

    Σ_i log₂ [d_i x_(t_i) − u_i]_S ≤ (1 + C_K(A,B)) n + o(n).       (1)

**Proof.** Let a_t count the earlier odd inputs and M_t = 2^t/3^(a_t).
Then M_t = 2^(o(n)), and M_t x_t changes by M_t/3 at odd steps. Put
r_i = u_i/d_i, X_i = M_(t_i)(x_(t_i) − r_i), D = ∏ d_i and integer
coordinates Z_i = 3^(a_last) D X_i. Use the coordinate forms at the finite
places of S. At ∞ use Z_1 and the differences Z_i − Z_(i−1). With
w_i = d_i x_(t_i) − u_i, the product of the forms equals

    D^K (∏[d_i]_S)/[D]_S^K · (∏[w_i]_S)^(−1) · |X_1| ∏_{i≥2}|X_i − X_(i−1)| / ∏ M_(t_i).

The denominator correction is ≤ 1, |X_1| ≤ 2^(n+o(n)) and
|X_i − X_(i−1)| ≤ 2^(o(n)) max(1, |r_i|, |r_(i−1)|). Write d_i = Q z_i
with z_i ≤ 1 and use min(z_i, z_(i−1)) ≥ z_i z_(i−1). This gives
D^K ∏ max(1,|r_i|,|r_(i−1)|) ≤ H^(K−1) Q^(K²−K+1), which yields C_K.

If (1) fails by a fixed multiple of n, the product is exponentially
small. After removing a common gcd, the p-adic Subspace Theorem
(Schlickewei) gives a fixed nontrivial linear relation on a subsequence.
But v₂(X_i) = t_i + v₂(w_i) − v₂(d_i) lies in
[t_i − Bn − o(n), t_i + (1+B)n + o(n)]. Since the dates are 4n apart,
consecutive valuations increase by ≥ n − o(n). So the first nonzero term
of the relation has a uniquely smallest valuation, which is a
contradiction.

## 2. From separated dates to density

Call a date bad if some admissible fraction at scale n = h_t saves
θ h_t − O(1), and assume Kθ > 1 + C_K. Fix R. By §3, outside o(N) dates
the next R h_t steps stay at log height h_t + o(h_t). Scan
chronologically, open a window of floor(R h_t) steps at each retained
bad date, and resume after it. By (1), the bad dates in a window lie in
at most K−1 intervals of length ceil(4n)+1. So the upper density is
≤ 5K/R, and R is arbitrary. For cycles, repeat the lap.

## 3. Local flatness

Let f_t = λ[x_t odd] − 1, and let g_t be the absolute mean of the next l
values of f. The sample mean of g tends to its limiting expectation,
which tends to 0 as l → ∞. A greedy covering by maximal violating
intervals shows that, outside O(Σ g/η) dates, every forward partial sum
satisfies |Σ_{s=t}^{t+j−1} f_s| ≤ ηR h_t + 2l for j ≤ R h_t. The log
increments differ from f by O(1/x). On escape, h_t → ∞ and
max_{t≤N} h_t = o(N), so end windows are negligible. Choose η, then l,
then N, and diagonalize. No mixing rate is used.

## 4. Consequences

* **Predictors.** Matching k bits from u/d (d odd) is equivalent to
  2^k | d x_t − u. Take A = B just below (Kθ−1)/K². For integers take
  B = 0, A < θ and K large.
* **Periodic parity words.** A word of period l with a ones has a
  rational phase with odd denominator dividing 2^l − 3^a and numerator
  ≤ 3^l. So short periods give forbidden predictors.
* **Numerals.** Put ε' = ε log₂ b < 1. A substring starting s digits from
  the low end, of length m ≥ ε h_t and period l, gives
  (b^l − 1) x_t ≡ u mod b^(s+m) with |u| ≤ 2b^(s+l) and
  u = (b^l−1)w − b^s v. Add the primes of b to S. Bin s log₂ b/h_t with
  mesh γ and lower edge z. If l log₂ b ≤ γ h_t, take θ = z + ε',
  A = z + 2γ and B = γ. With K > 2/ε' and γ small,
  Kθ − 1 − C_K ≥ Kε' − 1 − (K²+K−1)γ > 0. So c = γ/log₂ b.

## Controls, scope and open gaps

* **Mirror and +5.** The increment and valuation steps hold on positive
  high trajectories with the correction scaled by the translation, so
  both pass. No map is separated.
* **Cycles and escape.** Both are constrained only under the local
  flatness hypothesis, and neither is excluded.
* **Gaps.** A counterexample may have nonzero local drift even when its
  global drift vanishes. High rational complexity does not force descent.
  Can the residue patterns that sustain critical drift supply predictors
  below the bounds of §1?
