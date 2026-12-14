import Collatz.Core

namespace Collatz.SteeringCost

theorem endpoint (k j : Nat) :
    run (1 + 4^k * j) (2*k) = 1 + 3^k * j := by
  rw [show (4 : Nat)^k = 2^(2*k) by rw [Nat.pow_mul], affine,
    tail_ones, run_cycle 1 2 k (by rfl)]

private theorem five_bound (t : Nat) : run 5 t ≤ 8 := by
  have splitTime : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t := by omega
  rcases splitTime with h | h | h | h
  · rw [h]
    decide
  · rw [h]
    decide
  · rw [h]
    decide
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le h
  rw [e, run_add, show run 5 3 = 2 by rfl]
  exact Nat.le_trans (run_one s).2 (by decide)

theorem after_prefix {k j t : Nat} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hit : run (1 + 4^k * j) t = 5) : 2*k < t := by
  apply Nat.lt_of_not_ge
  intro early
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le early
  have eq := endpoint k j
  rw [e, run_add, hit] at eq
  have low : 3^2 * 1 ≤ 3^k * j :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) hj
  have high := five_bound s
  omega

theorem suffix {k j r : Nat} (hit : run (1 + 4^k * j) (2*k + r) = 5) :
    3^(odds (1 + 3^k * j) r + k) * j < 5 * 2^r := by
  rw [run_add, endpoint] at hit
  obtain ⟨c,e,_⟩ := cycle_eq (1 + 3^k * j) r
  rw [hit, Nat.mul_comm (2^r) 5, Nat.mul_add, Nat.mul_one] at e
  have pos : 0 < 3^odds (1 + 3^k * j) r := Nat.pow_pos (by decide)
  rw [Nat.pow_add, Nat.mul_assoc]
  omega

theorem bounded_slack {k j r M : Nat}
    (hit : run (1 + 4^k * j) (2*k + r) = 5)
    (cap : 5 * 2^r ≤ 3^k * M) :
    3^odds (1 + 3^k * j) r * j < M := by
  have h := Nat.lt_of_lt_of_le (suffix hit) cap
  rw [Nat.add_comm _ k, Nat.pow_add, Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

end Collatz.SteeringCost
