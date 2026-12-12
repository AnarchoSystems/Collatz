import obstructions.overlap.Ratios
import Collatz.Mirror

namespace Collatz.Joint
open Grouping

theorem plus_repeat (n : Nat) :
    run 1 (2*n)=1 ∧ offset 1 (2*n)=4^n-3^n := by
  have e : run 1 2=1 := rfl
  have h := run_cycle 1 2 n e
  have f := identity 1 (2*n)
  rw [h,cycle_odds 1 2 n e,show odds 1 2=1 by decide,Nat.one_mul,
    Nat.pow_mul,show 2^2=4 by decide] at f
  exact ⟨h,by omega⟩

theorem mirror_repeat (n : Nat) :
    Mirror.run 5 (3*n)=5 ∧ Mirror.odds 5 (3*n)=2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,Mirror.run_add,Mirror.odds_add,ih.1,ih.2,Mirror.cycle_5,
      show Mirror.odds 5 3=2 by decide,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem minus_repeat (n : Nat) :
    3^Mirror.odds 5 (3*n)*5 - 2^(3*n)*Mirror.run 5 (3*n) = (9^n-8^n)*5 := by
  rw [(mirror_repeat n).1,(mirror_repeat n).2,Nat.pow_mul,Nat.pow_mul,Nat.sub_mul]

/-- At these equal blocks the number used to bound the gcd in
Shared.lean vanishes, for either sign of the affine correction. -/
theorem equal_blocks (x s a : Nat) :
    (2^s*x)^2*(3^(a+a)*x) = (2^(s+s)*x)*(3^a*x)^2 := by
  rw [Nat.pow_two,Nat.pow_two,Nat.pow_add,Nat.pow_add]
  ac_rfl

end Collatz.Joint
