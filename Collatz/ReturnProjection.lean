import Std

/-!
Projecting short Collatz returns perpendicular to the correction vector.
A step records its even denominator, odd numerator, and the transferred
identity on a single integral projection. See updates/projected-returns.md.
-/
namespace Collatz.ReturnProjection

/-- Eliminate a common determinant after killing the correction vector. -/
theorem cancelAnchor {delta alpha d a x y D E : Int}
    (hne : delta ≠ 0)
    (hu : delta * E = D * alpha)
    (hw : delta * (d * y - a * x) = (d - a) * alpha) :
    d * (D * y - E) = a * (D * x - E) := by
  have h : delta * (d * (D * y - E) - a * (D * x - E)) = 0 := by
    calc
      _ = D * (delta * (d * y - a * x)) - (d - a) * (delta * E) := by grind
      _ = 0 := by rw [hu, hw]; grind
  have hzero := (Int.mul_eq_zero.mp h).resolve_left hne
  omega

private theorem stripOdd (n : Nat) (k z : Int)
    (h : (2:Int)^n ∣ (2*k+1)*z) : (2:Int)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ] at h ⊢
    have hz : (2:Int) ∣ z := by
      have hh : (2:Int) ∣ (2*k+1)*z :=
        Int.dvd_trans (Int.dvd_mul_left _ _) h
      exact ⟨((2*k+1)*z)/2 - k*z, by
        have h2 : (2*k+1)*z = 2 * (((2*k+1)*z)/2) := by omega
        grind⟩
    obtain ⟨w, hw⟩ := hz
    rw [hw] at h ⊢
    have hp : (2:Int)^n ∣ (2*k+1)*w := by
      apply Int.dvd_of_mul_dvd_mul_right (by decide : (2:Int) ≠ 0)
      rw [show (2*k+1)*w*2 = (2*k+1)*(2*w) by grind]
      exact h
    rw [Int.mul_comm 2 w]
    exact Int.mul_dvd_mul (ih w hp) (Int.dvd_refl _)

/-- A chain of projected coordinates with a common anchor D,E. -/
inductive Chain (D E : Int) : Nat → Int → Prop where
  | stop (x : Int) : Chain D E 0 x
  | step {n : Nat} {x y : Int} (b k : Int)
      (edge : (2*b)*(D*y-E) = (2*k+1)*(D*x-E))
      (tail : Chain D E n y) : Chain D E (n+1) x

theorem chainDiv {n : Nat} {D E x : Int} (h : Chain D E n x) :
    (2:Int)^n ∣ D*x-E := by
  induction h with
  | stop => simp
  | @step n x y b k edge tail ih =>
    apply stripOdd (n+1) k
    rw [← edge, Int.pow_succ, Int.mul_comm ((2:Int)^n) 2,
        Int.mul_assoc]
    exact Int.mul_dvd_mul (Int.dvd_refl _) (Int.dvd_mul_of_dvd_right ih)

/-- The two starts may be in unrelated chains. No binary order of the
determinant appears in the modulus. -/
theorem sameResidue {n : Nat} {j E x y : Int}
    (hx : Chain (2*j+1) E n x) (hy : Chain (2*j+1) E n y) :
    (2:Int)^n ∣ x-y := by
  apply stripOdd n j
  rw [show (2*j+1)*(x-y) = ((2*j+1)*x-E) - ((2*j+1)*y-E) by grind]
  exact Int.dvd_sub (chainDiv hx) (chainDiv hy)

end Collatz.ReturnProjection
