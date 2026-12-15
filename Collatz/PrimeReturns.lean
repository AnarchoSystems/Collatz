import Collatz.TurnDeadline

/-! Quantitative recurrence on the shifted observations of an escaping orbit.
The witnessing prime may depend on the horizon. No cycle claim is made. -/
namespace Collatz.TurnHits

/-- Number of shifted observations `target (run x i)`, `i < t`, divisible by `p`. -/
def primeVisits (x p : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => primeVisits x p t + (if p ∣ target (run x t) then 1 else 0)

theorem escape_many_hits {x k t : Nat} (esc : Escapes x)
    (long : 7^k * (5*x.log2 + 74) ≤ t) : 3*k < count x t := by
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le few
  have h := escape_deadline esc t
  have scaled := Nat.mul_le_mul_right (11^(count x t) * (5*x.log2 + 74))
    (Nat.pow_le_pow_left (by decide : 6 ≤ 11) d)
  have b := Nat.le_trans (Nat.mul_le_mul_left (6^d) h) scaled
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      Nat.add_comm d, ← hd] at b
  have c : 11^(3*k) ≤ 6^(3*k) * 7^k := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  have u := Nat.le_trans b (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_assoc] at u
  have := Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))
  omega

theorem escape_prime_returns {x k t : Nat} (esc : Escapes x)
    (long : 7^k * (5*x.log2 + 74) ≤ t) :
    ∃ p, (p = 5 ∨ p = 7 ∨ p = 11) ∧ k < primeVisits x p t := by
  have cover : ∀ s, count x s ≤ primeVisits x 5 s + primeVisits x 7 s + primeVisits x 11 s := by
    intro s
    induction s with
    | zero => simp [count, primeVisits]
    | succ s ih =>
      rw [count, primeVisits, primeVisits, primeVisits]
      unfold hit
      split <;> split <;> split <;> split <;> omega
  have := escape_many_hits esc long
  have := cover t
  by_cases a : k < primeVisits x 5 t
  · exact ⟨5, by decide, a⟩
  by_cases b : k < primeVisits x 7 t
  · exact ⟨7, by decide, b⟩
  exact ⟨11, by decide, by omega⟩

end Collatz.TurnHits
