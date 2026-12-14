/-!
# Arithmetic of a stopped ceiling recurrence

The ceiling step sends `n` to `(3*n + 1)/2` in natural numbers.
The low three bits determine the first two opportunities to stop at
an odd stage. The same residue controls the increment at the turn
of a two-exponent transfer.
-/

namespace Collatz.Polymaps.CeilingTransfer

def f (n : Nat) : Nat := (3 * n + 1) / 2

theorem twice_f (n : Nat) : 2 * f n = 3 * n + n % 2 := by
  unfold f
  omega

theorem f_growth {n : Nat} (hn : 0 < n) : n < f n := by
  have h := twice_f n
  omega

theorem odd_and_f_odd_iff (n : Nat) :
    (n % 2 = 1 ∧ f n % 2 = 1) ↔ n % 8 = 3 ∨ n % 8 = 7 := by
  unfold f
  omega

theorem odd_and_next_or_second_odd_iff (n : Nat) :
    (n % 2 = 1 ∧ (f n % 2 = 1 ∨ f (f n) % 2 = 1)) ↔
      n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 7 := by
  unfold f
  omega

theorem exponent_identity (n : Nat) : 24 * (n / 8) + 2 * f (n % 8) = 2 * f n := by
  rw [twice_f (n % 8), twice_f n]
  omega

def turnIncrement (r : Nat) : Nat := 1 + 2 * f r - 2 * r

theorem turn_increment (r : Nat) :
    0 < turnIncrement r ∧ turnIncrement r % 2 = 1 := by
  unfold turnIncrement
  rw [twice_f]
  omega

/-- The update sends `x/y` to `1/3 + (8/27)*(x/y)` and preserves the bound `9/19`. -/
theorem scaled_bound_invariant {x y : Nat} (h : 19 * x ≤ 9 * y) :
    19 * (9 * y + 8 * x) ≤ 9 * (27 * y) := by
  omega

theorem scaled_bound_below_half : 2 * 9 < (19 : Nat) := by decide

end Collatz.Polymaps.CeilingTransfer
