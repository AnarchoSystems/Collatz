import Collatz.polymaps.SignedGap

/-!
After matching the two leading factors, the first and last words
share the same odd multiplier and power of two. All corrections
are signed. The uniform dyadic gap estimate is a separate input.
-/

namespace Collatz.Polymaps.SidonCollision

theorem balanced_identity {x y z w u q p r a b c : Int}
    (first : q*y = u*x+a) (last : q*w = u*z+b)
    (middle : r*z = p*x+c) (collision : x*w = y*z) :
    z*(r*b-p*a) = b*c := by
  have hb : x*b = z*a := by grind
  grind

theorem bound {z b c delta : Int} {r G U : Nat}
    (hr : 0 < r) (hd : delta ≠ 0)
    (identity : z*delta = b*c)
    (gap : r*b.natAbs ≤ G*delta.natAbs)
    (offset : c.natAbs ≤ U*r) :
    z.natAbs ≤ G*U := by
  have ht := congrArg Int.natAbs identity
  rw [Int.natAbs_mul, Int.natAbs_mul] at ht
  have hpos := Nat.mul_pos hr (Int.natAbs_pos.mpr hd)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    r * delta.natAbs * z.natAbs = r * (z.natAbs * delta.natAbs) := by ac_rfl
    _ = r * (b.natAbs * c.natAbs) := by rw [ht]
    _ = r * b.natAbs * c.natAbs := by ac_rfl
    _ ≤ G * delta.natAbs * (U*r) := Nat.mul_le_mul gap offset
    _ = r * delta.natAbs * (G*U) := by ac_rfl

/-- Apply the signed gap after identifying the scaled difference with
the residual of the first word in reverse order. -/
theorem balanced_bound {x y z w u q p a b c : Int} {C U : Nat}
    {word : List (Nat × Int)}
    (hw : SignedGap.Admissible word) (hne : word ≠ [])
    (hc : ∀ t ∈ word, t.2.natAbs ≤ C)
    (first : q*y = u*x+a) (last : q*w = u*z+b)
    (middle : (2 : Int)^SignedGap.totalGap word*z = p*x+c)
    (collision : x*w = y*z)
    (expansion : (2 : Int)^SignedGap.totalGap word*b-p*a = SignedGap.residual b word)
    (offset : c.natAbs ≤ U*2^SignedGap.totalGap word) :
    z.natAbs ≤ (1+C)^word.length * U := by
  have he := balanced_identity first last middle collision
  rw [expansion] at he
  exact bound (Nat.pow_pos (by decide)) (SignedGap.residual_ne_zero b hw hne)
    he (SignedGap.gap_bound_uniform b hw hc) offset

/-- A mixed-slope square collision below the height cutoff. -/
theorem mixed_square :
    3*729+1 = 2^2*547 ∧ 3*547+1 = 2*821 ∧ 5*821-1 = 2^3*513 ∧
    3*513+1 = 2^2*385 ∧ 5*385-1 = 2^2*481 ∧ 3*481+1 = 2^2*361 ∧
    729*361 = 513^2 := by decide

end Collatz.Polymaps.SidonCollision
