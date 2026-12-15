import Collatz.Core

namespace Collatz.ShadowSeventeen

theorem batch (a j h t : Nat) (hj : j ≤ h) :
    run (a * (2^h - 17 + 2^h*t)) j =
    run (a * (2^h - 17)) j + 3^odds (a * (2^h - 17)) j * (a * 2^(h-j) * t) := by
  rw [← affine]
  have e : 2^j * 2^(h-j) = 2^h := by rw [← Nat.pow_add, Nat.add_sub_of_le hj]
  rw [Nat.mul_add]
  congr 1
  conv => lhs; rhs; rhs; lhs; rw [← e]
  ac_rfl

theorem lap (v : Nat) (h : 2^11 ∣ v+17) :
    (∀ i ≤ 11, v ≤ run v i) ∧ run v 11 + 17 = 2187 * ((v+17)/2048) := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => omega
  | succ t =>
    have hv : v = 2^11 - 17 + 2^11*t := by omega
    subst v
    constructor
    · intro i hi
      have cert : ∀ j : Fin 12, 2031 ≤ run 2031 j.val ∧
          2048 ≤ 3^odds 2031 j.val * 2^(11-j.val) := by decide
      have b : 2031 ≤ run 2031 i ∧ 2048 ≤ 3^odds 2031 i * 2^(11-i) :=
        cert ⟨i, by omega⟩
      have e := batch 1 i 11 t hi
      simp only [Nat.one_mul, ← Nat.mul_assoc] at e
      rw [e]
      exact Nat.add_le_add b.1 (Nat.mul_le_mul_right t b.2)
    · have e := batch 1 11 11 t (by decide)
      simp only [Nat.one_mul] at e
      rw [e]
      change 2170 + 2187 * (1 * t) + 17 = _
      omega

/-- All 11m prefixes stay above the initial floor. -/
theorem stay (m v : Nat) (h : 2^(11*m) ∣ v+17) :
    ∀ i ≤ 11*m, v ≤ run v i := by
  induction m generalizing v with
  | zero => intro i hi; rw [show i = 0 by omega, run]; exact Nat.le_refl _
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add] at h
    obtain ⟨t, ht⟩ := h
    rw [Nat.mul_assoc] at ht
    obtain ⟨b, e⟩ := lap v ⟨_, ht⟩
    have d : 2^(11*m) ∣ run v 11 + 17 := by
      rw [e, ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2^11)]
      exact ⟨2187*t, by ac_rfl⟩
    intro i hi
    by_cases small : i ≤ 11
    · exact b i small
    rw [show i = 11 + (i-11) by omega, run_add]
    exact Nat.le_trans (b 11 (by decide)) (ih _ d _ (by omega))

theorem drops (v : Nat) (h : 2^31 ∣ v+17) :
    3 * run (3*v) 8 < v ∧ 3 * run (5*v) 19 < v ∧
    3 * run (7*v) 25 < v ∧ 3 * run (243*v) 31 < v := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => omega
  | succ t =>
    have hv : v = 2^31 - 17 + 2^31*t := by omega
    subst v
    rw [batch 3 8 31 t (by decide), batch 5 19 31 t (by decide),
        batch 7 25 31 t (by decide), batch 243 31 31 t (by decide)]
    simp only [← Nat.mul_assoc (3 ^ _) (_ * 2 ^ _) t]
    change 3 * (679477243 + 679477248*t) < _ ∧
      3 * (134369279 + 134369280*t) < _ ∧
      3 * (714256699 + 714256704*t) < _ ∧
      3 * (129140162 + 129140163*t) < _
    omega

end Collatz.ShadowSeventeen
