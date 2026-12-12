import Collatz.Pump

/-! D1 and the first case of C5 in QUEUE.md. -/
namespace Collatz.Invariants
open Progressions Family

/-- D1. For b coprime to 6 the common divisor with b is invariant. -/
theorem gcd_step {b : Nat} (o : b%2=1) (m : b%3≠0) (x : Nat) :
    (stepB b x).gcd b = x.gcd b := by
  have c2 : Nat.Coprime 2 b := (unit2 o).symm
  have c3 : Nat.Coprime 3 b := (unit3 m).symm
  unfold stepB
  split
  · have e : x = 2*(x/2) := by omega
    conv => rhs; rw [e]
    exact (Nat.Coprime.gcd_mul_left_cancel _ c2).symm
  · have e : 3*x+b = 2*((3*x+b)/2) := by omega
    have h1 : (3*x+b).gcd b = ((3*x+b)/2).gcd b := by
      conv => lhs; rw [e]
      exact Nat.Coprime.gcd_mul_left_cancel _ c2
    rw [← h1,Nat.gcd_comm,show 3*x+b = b+3*x by omega]
    rw [show b+3*x = b+x*3 by omega]
    have : b.gcd (b+x*3) = b.gcd (x*3) := by
      rw [Nat.gcd_comm b (b+x*3),Nat.gcd_comm b (x*3)]
      simp
    rw [this,Nat.gcd_comm,Nat.Coprime.gcd_mul_right_cancel _ c3]

theorem gcd_run {b : Nat} (o : b%2=1) (m : b%3≠0) (x k : Nat) :
    (runB b x k).gcd b = x.gcd b := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (ih (stepB b x)).trans (gcd_step o m x)

/-- C5, first case. The denominator 2^t − 3^a equals one only for 4 − 3. -/
theorem unit_denominator {t a : Nat} (pa : 0<a) (e : 2^t = 3^a+1) : t=2 ∧ a=1 := by
  have m3 (a : Nat) : 3^a%8 = 1 ∨ 3^a%8 = 3 := by
    induction a with
    | zero => decide
    | succ a ih => rw [Nat.pow_succ]; omega
  have lt : t < 3 := by
    apply Nat.lt_of_not_ge; intro h
    have : 2^t%8 = 0 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.pow_add]; simp
    have := m3 a; omega
  have a3 : 3 ≤ 3^a := by simpa using Nat.pow_le_pow_right (show 0<3 by decide) pa
  have a1 : a = 1 := by
    apply Nat.le_antisymm _ pa
    apply Nat.le_of_not_gt; intro h
    have : 9 ≤ 3^a := by simpa using Nat.pow_le_pow_right (show 0<3 by decide) h
    have : 2^t ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    have : (2:Nat)^2 = 4 := rfl
    omega
  subst a1
  rcases t with _|_|_|t
  · simp at e
  · simp at e
  · exact ⟨rfl,rfl⟩
  · omega

end Collatz.Invariants
