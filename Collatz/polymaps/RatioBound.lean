import Collatz.polymaps.RatioExpansion
import Collatz.polymaps.RatioGap

namespace Collatz.Polymaps.RatioExpansion

open Collatz.Polymaps.RatioGap

/-- After leading cancellation the first-order signed sum forces a height bound. -/
theorem balanced {y : Int} {xs ys : List Int} {C s last : Nat}
    {word : List (Nat × Int)}
    (hw : Admissible C s last word)
    (hz : 2^last ≤ y.natAbs)
    (hx : ∀ u ∈ xs, Int.natAbs u ≤ (2*C)*2^last)
    (hy : ∀ u ∈ ys, Int.natAbs u ≤ (2*C)*2^last)
    (len : ys.length = xs.length)
    (hedge : xs.sum - ys.sum = signedSum word)
    (heq : factors y xs = factors y ys) :
    y.natAbs ≤ 2 * (1+4*C)^xs.length * (1+C)^(word.length-1) * 2^last := by
  have he : second y xs - second y ys = y * signedSum word * y^xs.length := by
    simp only [second, first, len, heq, ← hedge]
    grind
  have h := Nat.le_trans (Int.natAbs_sub_le (second y xs) (second y ys))
    (Nat.add_le_add (errors y xs hz hx).2 (errors y ys hz hy).2)
  rw [he, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, len, ← Nat.two_mul,
      show 2*(2*C) = 4*C by omega] at h
  have hzpos : 0 < 2^last := Nat.pow_pos (by decide)
  have hp := Nat.pow_pos (n:=xs.length) (Nat.lt_of_lt_of_le hzpos hz)
  have hb := Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc 2]; exact h :
    y.natAbs * (signedSum word).natAbs * y.natAbs^xs.length ≤
    2 * ((1+4*C)^xs.length * (2^last)^2) * y.natAbs^xs.length) hp
  apply Nat.le_of_mul_le_mul_right _ hzpos
  calc
    _ ≤ y.natAbs * ((1+C)^(word.length-1) * (signedSum word).natAbs) :=
        Nat.mul_le_mul_left _ (gap_bound hw)
    _ = (1+C)^(word.length-1) * (y.natAbs * (signedSum word).natAbs) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [Nat.pow_two]; ac_rfl

end Collatz.Polymaps.RatioExpansion
