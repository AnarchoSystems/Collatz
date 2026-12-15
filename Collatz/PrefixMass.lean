import Collatz.Core

/-! A maximal inequality for empirical Collatz parity prefixes.
Each split keeps one parity class, advancing its members one step.
The two integer reference weights need not be equal. -/

namespace Collatz.PrefixMass

def child (xs : List Nat) (r : Nat) : List Nat :=
  (xs.filter fun x => x % 2 == r).map step

/-- At some prefix through depth k, the empirical count is strictly
below z/d times its reference probability. -/
def thin (u v : Nat) : Nat → Nat → List Nat → Nat → Nat → Bool
  | d, z, xs, 0, _ => decide (d * xs.length < z)
  | d, z, xs, k+1, x =>
    decide (d * xs.length < z) ||
      thin u v (d * (u+v)) (z * (if x % 2 = 0 then u else v))
        (child xs (x % 2)) k (step x)

theorem split_count (xs : List Nat) (f g : Nat → Bool) :
    (xs.filter fun x => if x % 2 = 0 then f (step x) else g (step x)).length =
    ((child xs 0).filter f).length + ((child xs 1).filter g).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    unfold child at *
    rcases h with h | h
    · simp [List.filter_cons, h]
      split <;> simp [ih] <;> omega
    · simp [List.filter_cons, h]
      split <;> simp [ih] <;> omega

/-- At most z/d starts ever cross the strict lower boundary, uniformly
in the finite horizon. In particular set d = 2 and z = xs.length. -/
theorem maximal (u v : Nat) (pos : 0 < u+v) (k d z : Nat) (xs : List Nat) :
    d * (xs.filter (thin u v d z xs k)).length ≤ z := by
  by_cases h : d * xs.length < z
  · exact Nat.le_trans (Nat.mul_le_mul_left d (List.length_filter_le _ _)) (Nat.le_of_lt h)
  induction k generalizing d z xs with
  | zero =>
    have hf : (xs.filter fun _ => false) = [] := by induction xs <;> simp_all
    simp [hf, show thin u v d z xs 0 = fun _ => false from by funext x; simp [thin, h]]
  | succ k ih =>
    let f := thin u v (d * (u+v)) (z*u) (child xs 0) k
    let g := thin u v (d * (u+v)) (z*v) (child xs 1) k
    have e : thin u v d z xs (k+1) =
        fun x => if x % 2 = 0 then f (step x) else g (step x) := by
      funext x
      by_cases a : x % 2 = 0
      · simp [thin, h, a, f]
      · simp [thin, h, g, show x % 2 = 1 by omega]
    rw [e, split_count]
    have aux (w r : Nat) :
        d * (u+v) * ((child xs r).filter
          (thin u v (d * (u+v)) (z*w) (child xs r) k)).length ≤ z*w := by
      by_cases b : d * (u+v) * (child xs r).length < z*w
      · exact Nat.le_trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) (Nat.le_of_lt b)
      exact ih _ _ _ b
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_right_comm, Nat.mul_add, Nat.mul_add z]
    exact Nat.add_le_add (aux u 0) (aux v 1)

end Collatz.PrefixMass
