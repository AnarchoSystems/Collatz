import Collatz.Core

/-!
# Only the two-part of a modulus can certify descent

A *descent certificate of modulus `M` and horizon `k`* is the claim that every
sufficiently large `n` in some residue class modulo `M` drops below itself
within `k` steps. `Core.sieve_mod` uses certificates of this shape with
`M = 2^k`. This file shows that the odd part of the modulus contributes
nothing to such a certificate, however large it is.

* `affine_le`: the refined affine law
  `run (r + 2^k*j) t = run r t + 3^(odds r t) * 2^(k-t) * j` for `t ≤ k`.
  `Core.affine` is the case `t = k`.
* `heavy_no_descent`: if `2^t < 3^(odds r t)` for every `1 ≤ t ≤ k`, then
  **every** member of the class `r` mod `2^k` with class parameter above `r`
  fails to descend within `k` steps. Whether a class behaves this way is
  decided by `r mod 2^k` alone, which is what `Core.goodB` tests.
* `rise_witness`, `rise_class`, `rise_class_two_part`: for every odd `M`,
  every residue `r < M`, every horizon `k`, every two-part exponent `s` and
  every bound `L` there is `n > L` with `n % M = r`, `n ≡ -1 (mod 2^s)` and
  `n ≤ run n t` for all `t ≤ k`. By the Chinese remainder theorem this pins a
  full class modulo `2^s * M`.

Consequence: adding odd factors to the modulus of a deadline certificate is
free of content. The only congruence information that can bound a stopping
time is the two-part, and `Core.goodB k` already uses all of it at horizon
`k`. The barrier is sign blind: `Mirror.lean` has the same affine law, and
`2^k*m + 1` plays the role of `2^k*m - 1` for `3x-1`.
-/

namespace Collatz.OddModulus

/-! ## The refined affine law -/

/-- For `t ≤ k` the first `t` steps on the class `r` mod `2^k` are affine in the
class parameter, with the remaining binary scale explicit. -/
theorem affine_le (r j k t : Nat) (h : t ≤ k) :
    run (r + 2^k*j) t = run r t + 3^(odds r t) * 2^(k-t) * j := by
  induction t generalizing r k j with
  | zero => simp [run, odds]
  | succ t ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have p : 2^(k'+1)*j = 2*(2^k'*j) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    by_cases he : r % 2 = 0
    · have s : step (r + 2^(k'+1)*j) = step r + 2^k'*j := by
        rw [p]; generalize 2^k'*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih (step r) j k' (by omega), odds, he, Nat.zero_add]
      simp only [Nat.succ_sub_succ]
    · have ho : r % 2 = 1 := by omega
      have s : step (r + 2^(k'+1)*j) = step r + 2^k'*(3*j) := by
        rw [p, Nat.mul_left_comm (2^k') 3 j]
        generalize 2^k'*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih (step r) (3*j) k' (by omega), odds, ho, Nat.add_comm 1,
        Nat.pow_succ]
      simp only [Nat.succ_sub_succ]
      ac_rfl

/-! ## Heavy classes have no deadline -/

/-- If the parity word of `r` satisfies `2^t < 3^(odds r t)` at every time
`1 ≤ t ≤ k`, then every member of the class `r` mod `2^k` with class parameter
`j > r` stays at or above its start for `k` steps. -/
theorem heavy_no_descent (r k j : Nat) (hj : r < j)
    (heavy : ∀ t, 1 ≤ t → t ≤ k → 2^t < 3^(odds r t)) :
    ∀ t ≤ k, r + 2^k*j ≤ run (r + 2^k*j) t := by
  intro t ht
  rw [affine_le r j k t ht]
  by_cases h0 : t = 0
  · subst h0
    simp only [run, odds, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    omega
  · have hlt := heavy t (by omega) ht
    obtain ⟨c, hc⟩ : ∃ c, 3^(odds r t) = 2^t + (c+1) :=
      ⟨3^(odds r t) - 2^t - 1, by omega⟩
    have hsplit : 3^(odds r t) * 2^(k-t) = 2^k + (c+1) * 2^(k-t) := by
      rw [hc, Nat.add_mul, ← Nat.pow_add, show t + (k-t) = k by omega]
    have hpos : 0 < 2^(k-t) := Nat.pow_pos (by decide)
    have h1 : 1 ≤ (c+1) * 2^(k-t) :=
      Nat.le_trans (by omega : (1:Nat) ≤ c+1) (Nat.le_mul_of_pos_right _ hpos)
    have hbig : j ≤ (c+1) * 2^(k-t) * j := Nat.le_mul_of_pos_left _ (by omega)
    have hexp : 3^(odds r t) * 2^(k-t) * j = 2^k * j + (c+1) * 2^(k-t) * j := by
      rw [hsplit, Nat.add_mul]
    omega

/-- The same hypothesis refutes `Core.Good` at horizon `k`, which is the test
behind `Core.sieve_mod`. -/
theorem heavy_not_good (r k : Nat)
    (heavy : ∀ t, 1 ≤ t → t ≤ k → 2^t < 3^(odds r t)) : ¬ Good k r := by
  rintro ⟨t, ht, hlt, -⟩
  by_cases h0 : t = 0
  · subst h0
    simp only [odds, Nat.pow_zero] at hlt
    omega
  · exact Nat.not_lt_of_ge (Nat.le_of_lt (heavy t (by omega) ht)) hlt

/-- The class `-1` mod `2^k` is heavy: its word is all ones. -/
theorem ones_odds (k t : Nat) (h : t ≤ k) : odds (2^k - 1) t = t := by
  obtain ⟨d, rfl⟩ : ∃ d, k = t + d := ⟨k - t, by omega⟩
  have e : 2^(t+d) = 2^t * 2^d := Nat.pow_add 2 t d
  rw [e]
  exact (climb t (2^d) (Nat.pow_pos (by decide))).2

/-- So `heavy_no_descent` is not vacuous: the heavy hypothesis holds for
`r = 2^k - 1` at every horizon. -/
theorem ones_heavy (k : Nat) :
    ∀ t, 1 ≤ t → t ≤ k → 2^t < 3^(odds (2^k - 1) t) := by
  intro t h1 hk
  rw [ones_odds k t hk]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-! ## Odd moduli are powerless against long rises -/

/-- `(M+1)^k = 1 + M*W`: the only arithmetic input needed about odd moduli. -/
theorem succ_pow (M : Nat) : ∀ k, ∃ W, (M+1)^k = 1 + M*W := by
  intro k
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W*M + W + 1, ?_⟩
    have expand : (1 + M*W) * (M+1) = (M+1) + (M*W*M + M*W) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have target : 1 + M*(W*M + W + 1) = 1 + (M*(W*M) + M*W + M) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have assoc : M*(W*M) = M*W*M := (Nat.mul_assoc M W M).symm
    rw [Nat.pow_succ, hW, expand, target, assoc]
    omega

/-- For odd `M` the inverse of `2` modulo `M` is `(M+1)/2`, so `2^K` is
invertible: `2^K * ((M+1)/2)^K = 1 + M*W`. -/
theorem pow_unit (M : Nat) (hM : M % 2 = 1) (K : Nat) :
    ∃ W, 2^K * ((M+1)/2)^K = 1 + M*W := by
  have h2 : 2 * ((M+1)/2) = M + 1 := by omega
  obtain ⟨W, hW⟩ := succ_pow M K
  refine ⟨W, ?_⟩
  rw [← Nat.mul_pow, h2, hW]

/-- **The witness.** For odd `M`, any residue `r < M`, any binary scale `K` and
any bound `L` there is `m ≥ 2` with `2^K*m - 1 > L` in the class `r`. -/
theorem rise_witness (M : Nat) (hM : M % 2 = 1) (r K L : Nat) (hr : r < M) :
    ∃ m, 2 ≤ m ∧ L < 2^K*m - 1 ∧ (2^K*m - 1) % M = r ∧ 2^K ∣ 2^K*m := by
  have hM0 : 0 < M := by omega
  obtain ⟨W, hW⟩ := pow_unit M hM K
  refine ⟨(r+1) * ((M+1)/2)^K + M*(L+2), ?_, ?_, ?_, ⟨_, rfl⟩⟩
  · have : L + 2 ≤ M*(L+2) := Nat.le_mul_of_pos_left _ hM0
    omega
  · have hpos : 0 < 2^K := Nat.pow_pos (by decide)
    have h3 : L + 2 ≤ M*(L+2) := Nat.le_mul_of_pos_left _ hM0
    have h4 : (r+1) * ((M+1)/2)^K + M*(L+2)
        ≤ 2^K * ((r+1) * ((M+1)/2)^K + M*(L+2)) := Nat.le_mul_of_pos_left _ hpos
    omega
  · have hprod : 2^K * ((r+1) * ((M+1)/2)^K + M*(L+2))
        = (r+1) * (2^K * ((M+1)/2)^K) + M * (2^K * (L+2)) := by
      rw [Nat.mul_add, Nat.mul_left_comm (2^K) (r+1) _, Nat.mul_left_comm (2^K) M _]
    have hexp : (r+1) * (1 + M*W) = (r+1) + M*((r+1)*W) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    have hkey : 2^K * ((r+1) * ((M+1)/2)^K + M*(L+2)) - 1
        = r + M * ((r+1)*W + 2^K*(L+2)) := by
      rw [hprod, hW, hexp, Nat.mul_add M ((r+1)*W) (2^K*(L+2))]
      omega
    rw [hkey, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hr

/-- **Odd moduli do not constrain long rises.** Every residue class modulo an
odd `M` contains arbitrarily large integers whose orbit stays at or above the
start for `k` steps. -/
theorem rise_class (M : Nat) (hM : M % 2 = 1) (r k L : Nat) (hr : r < M) :
    ∃ n, L < n ∧ n % M = r ∧ ∀ t ≤ k, n ≤ run n t := by
  obtain ⟨m, hm, hL, hmod, -⟩ := rise_witness M hM r k L hr
  exact ⟨2^k*m - 1, hL, hmod, fun t ht => rising k m t hm ht⟩

/-- The two-part may be prescribed at the same time. With the Chinese remainder
theorem this fixes a full residue class modulo `2^s * M`. -/
theorem rise_class_two_part (M : Nat) (hM : M % 2 = 1) (r k s L : Nat) (hr : r < M) :
    ∃ n, L < n ∧ n % M = r ∧ (n + 1) % 2^s = 0 ∧ ∀ t ≤ k, n ≤ run n t := by
  obtain ⟨m, hm, hL, hmod, -⟩ := rise_witness M hM r (k+s) L hr
  refine ⟨2^(k+s)*m - 1, hL, hmod, ?_, fun t ht => rising (k+s) m t hm (by omega)⟩
  have hpos : 0 < 2^(k+s) := Nat.pow_pos (by decide)
  have hge : 1 ≤ 2^(k+s)*m := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hfac : 2^(k+s)*m = 2^s * (2^k*m) := by
    rw [Nat.pow_add, Nat.mul_comm (2^k) (2^s), Nat.mul_assoc]
  have hsucc : 2^(k+s)*m - 1 + 1 = 2^(k+s)*m := by omega
  rw [hsucc, hfac]
  exact Nat.mul_mod_right _ _

end Collatz.OddModulus
