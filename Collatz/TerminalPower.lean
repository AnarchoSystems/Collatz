import Collatz.Core

/-!
Inverse words in gaps one and two. The head of the list is the terminal
step and is undone first, so the input q traverses the list in reverse
on its way to y. A gap one (false) is one shortcut odd step; a gap two
(true) is an odd step followed by one halving.
-/
namespace Collatz.TerminalPower

def clock : List Bool → Nat
  | [] => 0
  | g :: w => clock w + (if g then 2 else 1)

def offset : List Bool → Nat
  | [] => 0
  | _ :: w => 2^(clock w) + 3 * offset w

private theorem cancel (n a b : Nat) (h : 2^n * a = 2^n + 3*b) :
    ∃ z, a = 3*z+1 ∧ 2^n*z = b := by
  induction n generalizing b with
  | zero =>
    simp at h
    exact ⟨b, by omega, by simp⟩
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc] at h
    have d : b = 2*(b/2) := by omega
    obtain ⟨z, ha, hz⟩ := ih (b/2) (by omega)
    refine ⟨z, ha, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.mul_assoc, hz]
    exact d.symm

private theorem edge (g : Bool) (x y : Nat)
    (h : (if g then 4 else 2)*y = 3*x+1) :
    x%2 = 1 ∧ run x (if g then 2 else 1) = y := by
  cases g <;> simp only [Bool.false_eq_true, ite_false, ite_true] at *
  · have hx : x%2 ≠ 0 := by omega
    simp [run, step, hx]
    omega
  · have hx : x%2 ≠ 0 := by omega
    have he : step x = 2*y := by simp [step, hx]; omega
    rw [run, he, run]
    simp [run, step]
    omega

theorem realize (w : List Bool) (q y : Nat) (hy : y%2 = 1)
    (h : 2^(clock w)*y = offset w + 3^w.length*q) :
    q%2 = 1 ∧ run q (clock w) = y := by
  induction w generalizing y with
  | nil =>
    simp [offset, clock] at h
    exact ⟨h ▸ hy, by simp [clock, run, h]⟩
  | cons g w ih =>
    have e : 2^clock w * ((if g then 4 else 2)*y) =
        2^clock w + 3*(offset w + 3^w.length*q) := by
      rw [clock, offset, List.length_cons, Nat.pow_add, Nat.pow_succ 3,
          Nat.mul_comm (3^w.length) 3, Nat.mul_assoc (2^clock w),
          Nat.mul_assoc 3, Nat.add_assoc, ← Nat.left_distrib] at h
      cases g <;> exact h
    obtain ⟨z, he, hz⟩ := cancel _ _ _ e
    obtain ⟨ho, hr⟩ := edge g z y he
    obtain ⟨hq, hw⟩ := ih z ho hz
    exact ⟨hq, by rw [clock, run_add, hw, hr]⟩

private theorem preserve (n t : Nat) : ∃ k, run (2^n) t = 2^k := by
  induction t generalizing n with
  | zero => exact ⟨n, rfl⟩
  | succ t ih =>
    cases n with
    | zero => exact ih 1
    | succ n =>
      have he : step (2^(n+1)) = 2^n := by
        rw [Nat.pow_succ]
        simp [step]
      rw [run, he]
      exact ih n

/-- If 3y+1 = 2^E with y > 1, the realized path from q to y meets no
power of two up to and including y. -/
theorem first_power (w : List Bool) (q y E : Nat) (hy : 1 < y)
    (ht : 3*y+1 = 2^E)
    (h : 2^(clock w)*y = offset w + 3^w.length*q) :
    q%2 = 1 ∧ run q (clock w) = y ∧
    ∀ i, i ≤ clock w → ∀ k, run q i ≠ 2^k := by
  have ho : y%2 = 1 := by
    cases E with
    | zero => simp at ht; omega
    | succ E => rw [Nat.pow_succ] at ht; omega
  obtain ⟨hq, hr⟩ := realize w q y ho h
  refine ⟨hq, hr, ?_⟩
  intro i hi k hk
  obtain ⟨j, hj⟩ := preserve k (clock w-i)
  rw [← hk, ← run_add, Nat.add_sub_of_le hi, hr] at hj
  cases j with
  | zero => simp at hj; omega
  | succ j => rw [Nat.pow_succ] at hj; omega

/-- Gap-two instance at exponent 82: y = (2^82 − 1)/3, word
[f,f,f,f,t,f,f] with clock 8 and offset 2579, so that
2^8·y = 2579 + 3^7·q. The submission reports this example as
rStation paper 105, Section 3.4; that attribution is unverified. -/
theorem example82 :
    run 188681609401825983066471 8 = 1611901092819505566274901 ∧
    ∀ i, i ≤ 8 → ∀ k, run 188681609401825983066471 i ≠ 2^k :=
  (first_power [false,false,false,false,true,false,false]
    188681609401825983066471 1611901092819505566274901 82
    (by decide) (by decide) (by decide)).2

end Collatz.TerminalPower
