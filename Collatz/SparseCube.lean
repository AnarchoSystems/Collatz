import Collatz.Core

namespace Collatz.SparseCube

theorem lower (x s : Nat) : 3 ^ odds x s * x ≤ 2 ^ s * run x s := by
  obtain ⟨c, h, _⟩ := cycle_eq x s
  omega

private theorem oneStep (z : Nat) : 2 * step z ≤ 3 ^ (z % 2) * z + 1 := by
  unfold step
  split
  · rename_i h
    rw [h, Nat.pow_zero, Nat.one_mul]
    omega
  · have h : z % 2 = 1 := by omega
    rw [h, Nat.pow_one]
    omega

/-- Prefix control bounds the additive error in units of the initial seed. -/
theorem envelope (x s r : Nat)
    (h : ∀ j < s, 2 ^ j ≤ 3 ^ odds x j * 2 ^ r) :
    2 ^ s * run x s ≤ 3 ^ odds x s * (x + s * 2 ^ r) := by
  induction s with
  | zero => simp [run, odds]
  | succ s ih =>
    specialize ih (fun j hj => h j (by omega))
    rw [run_add, odds_add, Nat.pow_succ, Nat.pow_add]
    simp only [run, odds, Nat.add_zero]
    have hp : 1 ≤ 3 ^ (run x s % 2) := Nat.pow_pos (by decide)
    calc
      _ = 2 ^ s * (2 * step (run x s)) := by rw [Nat.mul_assoc]
      _ ≤ 2 ^ s * (3 ^ (run x s % 2) * run x s + 1) :=
        Nat.mul_le_mul_left _ (oneStep _)
      _ = 3 ^ (run x s % 2) * (2 ^ s * run x s) + 2 ^ s := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
      _ ≤ 3 ^ (run x s % 2) * (3 ^ odds x s * (x + s * 2 ^ r)) +
          3 ^ (run x s % 2) * (3 ^ odds x s * 2 ^ r) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih)
          (Nat.le_trans (h s (by omega)) (Nat.le_mul_of_pos_left _ hp))
      _ = _ := by
        rw [← Nat.mul_add, ← Nat.mul_add, Nat.succ_mul, Nat.add_assoc,
          ← Nat.mul_assoc, Nat.mul_comm (3 ^ (run x s % 2))]

theorem separation (x y s r : Nat)
    (h : ∀ j < s, 2 ^ j ≤ 3 ^ odds x j * 2 ^ r)
    (he : run x s = run y s) (ha : odds x s = odds y s) :
    y ≤ x + s * 2 ^ r := by
  have b := lower y s
  rw [← he, ← ha] at b
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans b (envelope x s r h)) (Nat.pow_pos (by decide : 0 < 3))

theorem width (x y s r d : Nat)
    (h : ∀ j < s, 2 ^ j ≤ 3 ^ odds y j * 2 ^ r)
    (hc : 3 ^ odds y s * 2 ^ r ≤ 2 ^ s)
    (ha : odds x s = odds y s) (hd : y ≤ x + d * 2 ^ r) :
    run y s ≤ run x s + (d + s) := by
  have b := lower x s
  rw [ha] at b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := s))
  calc
    _ ≤ _ := envelope y s r h
    _ ≤ 3 ^ odds y s * (x + d * 2 ^ r + s * 2 ^ r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _)
    _ = 3 ^ odds y s * x + 3 ^ odds y s * 2 ^ r * (d + s) := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (d + s), Nat.mul_add, Nat.mul_assoc]
    _ ≤ _ := by
      rw [Nat.mul_add (2 ^ s)]
      exact Nat.add_le_add b (Nat.mul_le_mul_right _ hc)

end Collatz.SparseCube
