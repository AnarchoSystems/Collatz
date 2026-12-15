import Collatz.Core

/-! A reversible integer code for a sparse sequence of exceptions.
Default symbols cost at most a factor 1025/1024, even at small code values. -/
namespace Collatz.SparseBits

def push (b : Bool) (x : Nat) :=
  if b then 1025*x + 1024 else x + x/1024

theorem unique {b c : Bool} {x y : Nat} (h : push b x = push c y) : b = c ∧ x = y := by
  cases b <;> cases c <;> simp [push] at h ⊢ <;> omega

def pack (f : Nat → Bool) (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 => push (f n) (pack f z n)

def cost (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cost f n + (f n).toNat

theorem unpack {f g : Nat → Bool} {z w n : Nat} (h : pack f z n = pack g w n) :
    z = w ∧ ∀ i < n, f i = g i := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := unique h
    obtain ⟨e,u⟩ := ih b
    refine ⟨e,fun i hi => ?_⟩
    by_cases v : i=n
    · exact v.symm ▸ a
    exact u i (by omega)

theorem bound (f : Nat → Bool) (z n : Nat) :
    1024^n * (pack f z n + 1) ≤ 1025^n * (z+1) * 1024^cost f n := by
  induction n with
  | zero => simp [pack,cost]
  | succ n ih =>
    have step (x : Nat) (b : Bool) :
        1024 * (push b x + 1) ≤ 1025 * (x+1) * 1024^b.toNat := by
      cases b <;> simp [push] <;> omega
    rw [pack,cost,Nat.pow_succ,Nat.pow_succ,Nat.pow_add, Nat.mul_assoc (1024^n)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (step _ _))
    have v := Nat.mul_le_mul_right (1024^(f n).toNat) (Nat.mul_le_mul_left 1025 ih)
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at v ⊢
    exact v

set_option exponentiation.threshold 703 in
theorem size {f : Nat → Bool} {z n q r : Nat} (seed : z < 2^q) (few : cost f n ≤ r) :
    pack f z n < 2^(q+(n+702)/703+10*r) := by
  let a := (n+702)/703
  have ratio : 1025^n ≤ 1024^n * 2^a := by
    have l : n ≤ 703*a := by unfold a; omega
    have h := Nat.pow_le_pow_left (by decide +kernel : 1025^703 ≤ 1024^703*2) a
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
    rw [e,Nat.pow_add,Nat.pow_add,Nat.mul_right_comm] at h
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)) h)
      (Nat.pow_pos (by decide))
  have b := Nat.le_trans (bound f z n)
    (Nat.mul_le_mul (Nat.mul_le_mul ratio (show z+1 ≤ 2^q from seed))
      (Nat.pow_le_pow_right (by decide) few))
  rw [Nat.mul_assoc (1024^n),Nat.mul_comm (2^a),Nat.mul_assoc (1024^n)] at b
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))

end Collatz.SparseBits
