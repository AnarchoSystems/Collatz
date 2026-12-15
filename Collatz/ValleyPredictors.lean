import Std

/-! Finite divisibility for rational predictions on one Collatz segment.
The residual at an endpoint is the positive integer w = d x − u for
a reduced predictor u/d. Equal normalized errors at the endpoints
give the cross-multiplied hypothesis below. -/
namespace Collatz.ValleyPredictors

/-- At separation t with a odd steps, the two rational errors
w/d and z/e are related by the branch multiplier. -/
def SameError (t a w d z e : Nat) : Prop :=
  2^t * (d*z) = 3^a * (e*w)

/-- A factor away from 2 and 3 sees the same numerator at both ends. -/
theorem rough_transfer {t a w d z e R : Nat}
    (h : SameError t a w d z e)
    (left : Nat.Coprime w d) (right : Nat.Coprime z e)
    (two : Nat.Coprime R 2) (three : Nat.Coprime R 3) :
    R ∣ w ↔ R ∣ z := by
  unfold SameError at h
  constructor
  · intro hw
    have hz : R ∣ 2^t * (d*z) := by
      rw [h]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hw e) _
    exact (Nat.Coprime.coprime_dvd_left hw left).dvd_of_dvd_mul_left
      ((two.pow_right t).dvd_of_dvd_mul_left hz)
  · intro hz
    have hw : R ∣ 3^a * (e*w) := by
      rw [← h]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hz d) _
    exact (Nat.Coprime.coprime_dvd_left hz right).dvd_of_dvd_mul_left
      ((three.pow_right a).dvd_of_dvd_mul_left hw)

/-- A binary hit at the end and all odd steps can be charged together,
retaining any factor R of the end numerator coprime to six. -/
theorem binary_charge {t a w d z e k R : Nat}
    (h : SameError t a w d z e) (hit : 2^k ∣ z)
    (hz : R ∣ z) (two : Nat.Coprime R 2) (three : Nat.Coprime R 3) :
    R * 2^k * 3^a ∣ d*z := by
  have ha : 3^a ∣ d*z := by
    apply (((by decide : Nat.Coprime 3 2).pow_left a).pow_right t).dvd_of_dvd_mul_left
    exact ⟨e*w, h⟩
  have hc := (three.pow_right a).mul_left
    (((by decide : Nat.Coprime 2 3).pow_left k).pow_right a)
  exact hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_mul_left_of_dvd ((two.pow_right k).mul_dvd_of_dvd_of_dvd hz hit) d) ha

/-- At an odd base p the initial hit pays together with all t steps. -/
theorem odd_charge {t a w d z e p k R : Nat}
    (h : SameError t a w d z e) (hit : p^k ∣ w)
    (hw : R ∣ w) (two : Nat.Coprime R 2) (base : Nat.Coprime R p)
    (odd : Nat.Coprime p 2) :
    R * p^k * 2^t ∣ e*w := by
  have ht : 2^t ∣ e*w := by
    apply (((by decide : Nat.Coprime 2 3).pow_left t).pow_right a).dvd_of_dvd_mul_left
    exact ⟨d*z, h.symm⟩
  have hc := (two.pow_right t).mul_left ((odd.pow_left k).pow_right t)
  exact hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_mul_left_of_dvd ((base.pow_right k).mul_dvd_of_dvd_of_dvd hw hit) e) ht

end Collatz.ValleyPredictors
