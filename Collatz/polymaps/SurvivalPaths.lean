/-!
# Gap divisibility along a shared residue word

The branch at residue `r` sends `D*k+r` to `E*k+c r`. Offsets
cancel for inputs taking the same branch. Along a common word of length
`t`, the reduced slope `A/B` therefore forces divisibility by `B^t`
of the initial gap.
-/

namespace Collatz.Polymaps.SurvivalPaths

def step (D E : Nat) (c : Nat → Nat) (x : Nat) : Nat :=
  E * (x / D) + c (x % D)

def orbit (D E : Nat) (c : Nat → Nat) (t x : Nat) : Nat :=
  Nat.repeat (step D E c) t x

def SameResidueWord (D E : Nat) (c : Nat → Nat) (x y t : Nat) : Prop :=
  ∀ i, i < t → orbit D E c i x % D = orbit D E c i y % D

private theorem gap_eq_mul_quotient_gap {D x y : Nat} (h : x % D = y % D) :
    y - x = D * (y / D - x / D) := by
  calc
    y - x = (D * (y / D) + y % D) - (D * (x / D) + x % D) := by
      rw [Nat.div_add_mod, Nat.div_add_mod]
    _ = D * (y / D - x / D) := by rw [h, Nat.add_sub_add_right, Nat.mul_sub]

theorem step_gap {A B D E x y : Nat} (c : Nat → Nat)
    (hslope : B * E = A * D) (h : x % D = y % D) :
    B * (step D E c y - step D E c x) = A * (y - x) := by
  unfold step
  rw [h, Nat.add_sub_add_right, ← Nat.mul_sub, ← Nat.mul_assoc, hslope,
    Nat.mul_assoc, ← gap_eq_mul_quotient_gap h]

theorem word_gap_identity {A B D E x y t : Nat} {c : Nat → Nat}
    (hslope : B * E = A * D) (h : SameResidueWord D E c x y t) :
    B ^ t * (orbit D E c t y - orbit D E c t x) = A ^ t * (y - x) := by
  induction t with
  | zero => simp [orbit, Nat.repeat]
  | succ t ih =>
    have hprefix : SameResidueWord D E c x y t := fun i hi => h i (by omega)
    have hlast := h t (Nat.lt_succ_self t)
    calc
      B ^ (t + 1) * (orbit D E c (t + 1) y - orbit D E c (t + 1) x) =
          B ^ t * (B * (step D E c (orbit D E c t y) - step D E c (orbit D E c t x))) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        rfl
      _ = B ^ t * (A * (orbit D E c t y - orbit D E c t x)) := by
        rw [step_gap c hslope hlast]
      _ = A * (B ^ t * (orbit D E c t y - orbit D E c t x)) := by ac_rfl
      _ = A ^ (t + 1) * (y - x) := by
        rw [ih hprefix, Nat.pow_succ]
        ac_rfl

private theorem pow_dvd_of_dvd_product {A B t z : Nat} (hcoprime : Nat.gcd A B = 1)
    (h : B ^ t ∣ A ^ t * z) : B ^ t ∣ z := by
  have hg : Nat.gcd (B ^ t) (A ^ t) = 1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by rwa [Nat.gcd_comm B A])
  have hz := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  simpa only [hg, Nat.one_mul] using hz

theorem word_gap_dvd {A B D E x y t : Nat} {c : Nat → Nat}
    (hslope : B * E = A * D) (hcoprime : Nat.gcd A B = 1)
    (h : SameResidueWord D E c x y t) : B ^ t ∣ y - x :=
  pow_dvd_of_dvd_product hcoprime ⟨_, (word_gap_identity hslope h).symm⟩

theorem word_gap_lower_bound {A B D E x y t : Nat} {c : Nat → Nat}
    (hslope : B * E = A * D) (hcoprime : Nat.gcd A B = 1)
    (h : SameResidueWord D E c x y t) (hxy : x < y) : B ^ t ≤ y - x :=
  Nat.le_of_dvd (by omega) (word_gap_dvd hslope hcoprime h)

/-- Agreement at the final state adds a factor of the residue modulus to the gap. -/
theorem word_gap_dvd_with_final_residue {A B D E x y t : Nat} {c : Nat → Nat}
    (hD : 0 < D) (hslope : B * E = A * D) (hcoprime : Nat.gcd A B = 1)
    (h : SameResidueWord D E c x y t)
    (hend : orbit D E c t x % D = orbit D E c t y % D) : D * B ^ t ∣ y - x := by
  have hstart : x % D = y % D := by
    cases t with
    | zero => exact hend
    | succ t => exact h 0 (Nat.zero_lt_succ t)
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hstart.symm)
  have hdend := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hend.symm)
  have hdprod : D * B ^ t ∣ A ^ t * (y - x) := by
    rw [← word_gap_identity hslope h, Nat.mul_comm D]
    exact Nat.mul_dvd_mul_left _ hdend
  rw [hu, Nat.mul_left_comm (A ^ t) D u] at hdprod
  have hu' := pow_dvd_of_dvd_product hcoprime (Nat.dvd_of_mul_dvd_mul_left hD hdprod)
  rw [hu]
  exact Nat.mul_dvd_mul_left D hu'

end Collatz.Polymaps.SurvivalPaths
