import Mathlib
import Sieve.PrimeReuse

namespace Collatz.SupportWords

variable {a b c x y z w d : ℕ}

/-- A minimum followed by two odd phases bounds both leading exponents. -/
theorem first_two (large : 1 < x) (xy : x ≤ y) (xz : x ≤ z)
    (pa : 0 < a)
    (first : 2^a*y = 3*x+1) (second : 2^b*z = 3*y+1) :
    a = 1 ∧ b ≤ 2 := by
  have ha : a = 1 := by
    by_cases h : a = 1
    · exact h
    have low : 2^2 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    have bad : 4*y ≤ 3*x+1 := by
      rw [← first]
      exact Nat.mul_le_mul_right y low
    omega
  rw [ha] at first
  change 2*y = 3*x+1 at first
  by_cases h : b ≤ 2
  · exact ⟨ha,h⟩
  have low : 2^3 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
  have bad : 8*z ≤ 3*y+1 := by
    rw [← second]
    exact Nat.mul_le_mul_right z low
  omega

/-- The third exponent disappears from the endpoint correction. -/
theorem three_jump_reuse (first : 2*y = 3*x+1)
    (second : 2^b*z = 3*y+1) (third : 2^c*w = 3*z+1)
    (dx : d ∣ x) (dw : d ∣ w) : d ∣ 15+2*2^b := by
  have eq : 2*2^b*(2^c*w) = 27*x+(15+2*2^b) := by
    calc
      _ = 6*(2^b*z)+2*2^b := by rw [third]; ring
      _ = 9*(2*y)+6+2*2^b := by rw [second]; ring
      _ = _ := by rw [first]; ring
  have left : d ∣ 2*2^b*(2^c*w) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dw _) _
  rw [eq] at left
  have right : d ∣ 27*x := dvd_mul_of_dvd_right dx _
  simpa using Nat.dvd_sub left right

/-- A product of correction bounds covering all shared powers leaves a
private prime power when the phase exceeds the product. -/
theorem private_power (positive : 0 < d) (large : d < x)
    (cover : ∀ t : ℕ, t ∣ x → (t ∣ y ∨ t ∣ z ∨ t ∣ w) → t ∣ d) :
    ∃ p e, Nat.Prime p ∧ p^e ∣ x ∧ ¬ p^e ∣ y ∧ ¬ p^e ∣ z ∧ ¬ p^e ∣ w := by
  by_cases found : ∃ p e, Nat.Prime p ∧ p^e ∣ x ∧ ¬ p^e ∣ y ∧ ¬ p^e ∣ z ∧ ¬ p^e ∣ w
  · exact found
  have xd : x ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e pp px
    apply cover _ px
    by_cases hy : p^e ∣ y
    · exact Or.inl hy
    by_cases hz : p^e ∣ z
    · exact Or.inr (Or.inl hz)
    by_cases hw : p^e ∣ w
    · exact Or.inr (Or.inr hw)
    exact (found ⟨p,e,pp,px,hy,hz,hw⟩).elim
  exact (large.not_ge (Nat.le_of_dvd positive xd)).elim

/-- The non-adjacent gcds in the four-position window. -/
theorem window_bounds (large : 1 < x) (xy : x ≤ y) (xz : x ≤ z)
    (pa : 0 < a) (first : 2^a*y = 3*x+1)
    (second : 2^b*z = 3*y+1) (third : 2^c*w = 3*z+1) :
    x.gcd z ≤ 5 ∧ y.gcd w ≤ 7 ∧ x.gcd w ≤ 23 := by
  obtain ⟨ha,hb⟩ := first_two large xy xz pa first second
  have f := PrimeReuse.reused_dvd_one first second
    (Nat.gcd_dvd_left x z) (Nat.gcd_dvd_right x z)
  have g := PrimeReuse.reused_dvd_one second third
    (Nat.gcd_dvd_left y w) (Nat.gcd_dvd_right y w)
  rw [ha] at first f
  have h := three_jump_reuse first second third
    (Nat.gcd_dvd_left x w) (Nat.gcd_dvd_right x w)
  have low : 2^b ≤ 2^2 := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  change 2^b ≤ 4 at low
  have f5 : x.gcd z ≤ 5 := Nat.le_of_dvd (by decide : 0 < 5) f
  have g7 : y.gcd w ≤ 7 :=
    (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 3) (Nat.le_add_left ..)) g).trans
      (Nat.add_le_add low (Nat.le_refl 3))
  have h23 : x.gcd w ≤ 23 :=
    (Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide : 0 < 15) (Nat.le_add_right ..)) h).trans
      (Nat.add_le_add (Nat.le_refl 15) (Nat.mul_le_mul_left 2 low))
  exact ⟨f5,g7,h23⟩

end Collatz.SupportWords
