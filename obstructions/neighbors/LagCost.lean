import obstructions.neighbors.Return

namespace Collatz.Coupling
open Progressions

def tax (n : Nat) : Nat := if n=0 then 0 else n+tax (n/2)
termination_by n
decreasing_by omega

theorem tax_bound (n : Nat) : tax n ≤ 2*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [tax]
    split
    · omega
    have := ih (n/2) (by omega)
    omega

theorem residue (n : Nat) : 3^n%8=1 ∨ 3^n%8=3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with i|i <;> rw [i] <;> decide

theorem doubled (n r : Nat) (e : EqMod (2^(r+2)) 1 (3^(n+n))) :
    EqMod (2^r) 1 (3^n) := by
  let z := 3^n
  have p : 0<z := Nat.pow_pos (by decide)
  have g : ∃ v, v%2=1 ∧ (z+1 ∣ 4*v) := by
    rcases residue n with a|a
    · refine ⟨(z+1)/2,by unfold z; omega,2,by unfold z; omega⟩
    · refine ⟨(z+1)/4,by unfold z; omega,1,by unfold z; omega⟩
  obtain ⟨v,hv,div⟩ := g
  rw [Nat.pow_add 3] at e
  have h := (EqMod.diff (Nat.le_trans p (Nat.le_mul_of_pos_right _ p))).mp e.symm
  have j : 2^r*4 ∣ (z-1)*(z+1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,show z*z+z-(z+1)=z*z-1 by omega]
    rwa [Nat.pow_add] at h
  have s := Nat.dvd_trans j (Nat.mul_dvd_mul_left (z-1) div)
  rw [Nat.mul_left_comm,Nat.mul_comm (2^r)] at s
  have t := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) s
  have a := (unit2 hv).symm.pow_left r
  exact ((EqMod.diff (show 1 ≤ z from p)).mpr (a.dvd_of_dvd_mul_right t)).symm

theorem valuation (n r : Nat) (p : 0<n) (e : EqMod (2^r) 1 (3^n)) :
    r + 2*tax (n-1) ≤ 2*tax n := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    have t : tax n = n+tax (n/2) := by rw [tax]; split <;> omega
    have u : tax (n-1) = n-1+tax ((n-1)/2) := by
      conv => lhs; rw [tax]
      split
      · rw [show (n-1)/2=n-1 by omega]; simp [show n-1=0 by omega,tax]
      · rfl
    by_cases h : n%2=0
    · have a : EqMod (2^(r-2)) 1 (3^(n/2)) := by
        by_cases q : r<2
        · simp [EqMod,Nat.mod_one,show r-2=0 by omega]
        apply doubled
        rwa [show n/2+n/2=n by omega,Nat.sub_add_cancel (by omega)]
      have b := ih (n/2) (by omega) (r-2) (by omega) a
      rw [show (n-1)/2=n/2-1 by omega] at u
      omega
    have b : r < 2 := by
      apply Nat.lt_of_not_ge
      intro q
      have g := e.weaken (Nat.pow_dvd_pow 2 q)
      unfold EqMod at g
      rw [show n=n/2+n/2+1 by omega,Nat.pow_succ 3,Nat.pow_add 3,Nat.mul_mod,
        Nat.mul_mod (3^(n/2))] at g
      have v : 3^(n/2)%2^2=1 ∨ 3^(n/2)%2^2=3 := by have := residue (n/2); omega
      rcases v with v|v <;> rw [v] at g <;> revert g <;> decide
    rw [show (n-1)/2=n/2 by omega] at u
    omega

def lag (d x y : Nat) := Return.delay x y (Return.cap d d)

theorem lag_bound (d x y : Nat) : lag d x y ≤ 2*d :=
  Nat.le_trans (Return.spec ..).1 (Return.spec ..).1

theorem lag_cost (d x y : Nat) :
    2*lag d x y + 6*tax (d-1) + (if d=0 then 0 else 2) ≤ 6*tax d := by
  by_cases q : d=0
  · subst d; have := lag_bound 0 x y; simp; omega
  have a := (Return.spec x y (Return.cap d d)).1
  have b := valuation d (Return.cap d d) (by omega) (Return.spec ..).2
  have c := valuation d 1 (by omega) (by
    unfold EqMod
    exact (odd_pow d).symm)
  rw [ite_eq_right q]; unfold lag; omega

def toll (i : Nat) := 6*tax (i-1)+6*tax (i+1)
def curve (H : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => curve H i + (40*H-toll i)

theorem toll_bound (H i : Nat) (l : i < H) : toll i ≤ 24*H := by
  have := tax_bound (i-1)
  have := tax_bound (i+1)
  unfold toll; omega

theorem curve_top (H d : Nat) : curve H d ≤ 40*d*H := by
  induction d with
  | zero => simp [curve]
  | succ d ih =>
    rw [curve,Nat.mul_succ,Nat.add_mul]
    omega

theorem curve_floor (H d : Nat) : min d H * H ≤ curve H d := by
  induction d with
  | zero => simp [curve]
  | succ d ih =>
    rw [curve]
    by_cases q : d<H
    · have := toll_bound H d q
      rw [Nat.min_eq_left (by omega : d+1≤H),Nat.succ_mul]
      rw [Nat.min_eq_left (by omega)] at ih
      omega
    rw [Nat.min_eq_right (by omega : H≤d+1)]
    rw [Nat.min_eq_right (by omega)] at ih
    omega

theorem curvature {H d : Nat} (l : d+1 < H) (u v s t : Nat) :
    curve H (d+2)+2*lag (d+2) u v + (curve H d+2*lag d s t)+2 ≤ 2*curve H (d+1) := by
  have := toll_bound H (d+1) l
  have := toll_bound H d (by omega)
  have a := lag_cost (d+2) u v
  have b := lag_cost d s t
  rw [curve,curve]
  unfold toll at *
  simp only [Nat.add_sub_cancel,show d+2-1=d+1 by omega,show d+1+1=d+2 by rfl] at *
  rw [ite_eq_right (by omega : d+2 ≠ 0)] at a
  omega

end Collatz.Coupling
