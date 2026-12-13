import Collatz.Core
import Collatz.Mirror

namespace Collatz.DigitGrid

/-- All the high parts agree, even when the deleted lengths depend on
the actual parity itinerary. -/
theorem quotient (x t : Nat) :
    run x t / 3^odds x t = x / 2^t := by
  induction t generalizing x with
  | zero => simp [run,odds]
  | succ t ih =>
    rw [run,odds,Nat.pow_add,Nat.mul_comm,← Nat.div_div_eq_div_mul,ih,
      Nat.div_div_eq_div_mul,Nat.pow_succ',← Nat.div_div_eq_div_mul x]
    by_cases h : x%2=0
    · simp [h,step]
    have o : x%2=1 := by omega
    rw [o,Nat.pow_one,Nat.mul_comm (2^t),← Nat.div_div_eq_div_mul]
    rw [show step x/3=x/2 by unfold step; split <;> omega]

theorem mirror_quotient (x t : Nat) :
    Mirror.run x t / 3^Mirror.odds x t = x / 2^t := by
  induction t generalizing x with
  | zero => simp [Mirror.run,Mirror.odds]
  | succ t ih =>
    rw [Mirror.run,Mirror.odds,Nat.pow_add,Nat.mul_comm,← Nat.div_div_eq_div_mul,ih,
      Nat.div_div_eq_div_mul,Nat.pow_succ',← Nat.div_div_eq_div_mul x]
    by_cases h : x%2=0
    · simp [h,Mirror.step]
    have o : x%2=1 := by omega
    rw [o,Nat.pow_one,Nat.mul_comm (2^t),← Nat.div_div_eq_div_mul]
    rw [show Mirror.step x/3=x/2 by unfold Mirror.step; split <;> omega]

/-- Finitely many nonzero terms, even though no cutoff is specified. -/
def tails (b x : Nat) : Nat :=
  if 1<b ∧ 0<x then x/b + tails b (x/b) else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

def digits (b x : Nat) : Nat :=
  if 1<b ∧ 0<x then x%b + digits b (x/b) else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem split_tails {b : Nat} (p : 1<b) (x : Nat) :
    tails b x=x/b+tails b (x/b) := by
  by_cases z : x=0
  · simp [z]
  rw [tails,ite_eq_left ⟨p,by omega⟩]

theorem split_digits {b : Nat} (p : 1<b) (x : Nat) :
    digits b x=x%b+digits b (x/b) := by
  by_cases z : x=0
  · simp [z]
  rw [digits,ite_eq_left ⟨p,by omega⟩]

theorem two (x : Nat) : digits 2 x+tails 2 x=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · subst x; rw [tails,digits]; simp
    have := ih (x/2) (Nat.div_lt_self (by omega) (by decide))
    rw [split_digits (by decide),split_tails (by decide)]; omega

theorem three (x : Nat) : digits 3 x+2*tails 3 x=x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · subst x; rw [tails,digits]; simp
    have := ih (x/3) (Nat.div_lt_self (by omega) (by decide))
    rw [split_digits (by decide),split_tails (by decide)]; omega

/-- Sum of floor(x/(2^i 3^j)) over i≥0 and j≥1. -/
def grid (x : Nat) : Nat :=
  if 0<x then tails 3 x + grid (x/2) else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem row (x : Nat) : grid x = tails 3 x + grid (x/2) := by
  by_cases z : x=0
  · subst x; rw [tails]; simp
  rw [grid,ite_eq_left (by omega)]

theorem column (x : Nat) : grid x = grid (x/3)+x/3+tails 2 (x/3) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · subst x; rw [tails]; simp
    have e := ih (x/2) (Nat.div_lt_self (by omega) (by decide))
    rw [row,e,split_tails (by decide : 1<3),row (x/3),split_tails (by decide : 1<2) (x/3),
      show x/2/3=x/3/2 by omega]
    omega

theorem grid_le (x : Nat) : grid x≤x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases z : x=0
    · subst x; rw [grid]; simp
    have := ih (x/3) (Nat.div_lt_self (by omega) (by decide))
    have := two (x/3)
    rw [column]; omega

def energy (x : Nat) := 2*(x-grid x)

theorem binary (x : Nat) : energy x = energy (x/2) + digits 3 x + x%2 := by
  unfold energy
  have := grid_le x
  have := grid_le (x/2)
  have := row x
  have := three x
  omega

theorem ternary (x : Nat) : energy x = energy (x/3) + 2*digits 2 (x/3) + 2*(x%3) := by
  unfold energy
  have := grid_le x
  have := grid_le (x/3)
  have := column x
  have := two (x/3)
  omega

theorem plus (x : Nat) :
    energy (step x)+digits 3 x=energy x+x%2*(2*digits 2 x+1) := by
  have f := binary x
  unfold step; split
  · rename_i h; rw [h,Nat.zero_mul]; omega
  have o : x%2=1 := by omega
  have g := ternary ((3*x+1)/2)
  rw [show (3*x+1)/2/3=x/2 by omega,show (3*x+1)/2%3=2 by omega] at g
  rw [o,split_digits (by decide : 1<2) x]
  omega

theorem minus (x : Nat) :
    energy (Mirror.step x)+digits 3 x+x%2=energy x+x%2*(2*digits 2 x) := by
  have f := binary x
  unfold Mirror.step; split
  · rename_i h; rw [h,Nat.zero_mul]; omega
  have o : x%2=1 := by omega
  have g := ternary ((3*x-1)/2)
  rw [show (3*x-1)/2/3=x/2 by omega,show (3*x-1)/2%3=1 by omega] at g
  rw [o,split_digits (by decide : 1<2) x]
  omega

def total (f g : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => g x + total f g (f x) t

def oddBits (x : Nat) := x%2 * digits 2 x

theorem ledger (x t : Nat) :
    energy (run x t) + total step (digits 3) x t =
      energy x + 2*total step oddBits x t + odds x t := by
  induction t generalizing x with
  | zero => simp [run,total,odds]
  | succ t ih =>
    rw [run,total,total,odds,oddBits]
    have := ih (step x)
    have h := plus x
    rw [Nat.mul_add (x%2),Nat.mul_one,Nat.mul_left_comm (x%2)] at h <;> omega

theorem mirror_ledger (x t : Nat) :
    energy (Mirror.run x t) + total Mirror.step (digits 3) x t + Mirror.odds x t =
      energy x + 2*total Mirror.step oddBits x t := by
  induction t generalizing x with
  | zero => simp [Mirror.run,total,Mirror.odds]
  | succ t ih =>
    rw [Mirror.run,total,total,Mirror.odds,oddBits]
    have := ih (Mirror.step x)
    have h := minus x
    rw [Nat.mul_left_comm] at h
    omega

theorem cycle {x t : Nat} (e : run x t=x) :
    total step (digits 3) x t=2*total step oddBits x t+odds x t := by
  have := ledger x t
  rw [e] at this
  omega

theorem mirror_cycle {x t : Nat} (e : Mirror.run x t=x) :
    total Mirror.step (digits 3) x t + Mirror.odds x t=2*total Mirror.step oddBits x t := by
  have := mirror_ledger x t
  rw [e] at this
  omega

theorem lower (x k : Nat) (p : 2^k≤x) : k+1≤energy x := by
  have positive (y : Nat) (h : 0<y) : 0<digits 3 y := by
    induction y using Nat.strongRecOn with
    | ind y ih =>
      rw [split_digits (by decide : 1<3)]
      by_cases c : y%3=0
      · have := ih (y/3) (by omega) (by omega); omega
      omega
  induction k generalizing x with
  | zero =>
    have := positive x p
    have := binary x
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at p
    have := ih (x/2) (by omega)
    have := positive x (by have := Nat.two_pow_pos k; omega)
    have := binary x
    omega

end Collatz.DigitGrid
