import obstructions.neighbors.Meeting
import obstructions.neighbors.SquareRoot

namespace Collatz.Coupling
open Boundaries

theorem block :
    ∃ C : Nat, ∀ H m, H*miss m (3*m+2) 0 1 (H^2) ≤ 2^(H^2)*C := by
  let R := cutoff
  let D := 2*R^2+3
  let C := 2^D*(expense R D+D)
  refine ⟨1000000061+C+D,fun H m => ?_⟩
  by_cases dh : D ≤ H
  · have fit : Fits m (3*m+2) (1-0) 1 := by simp [Fits]; omega
    have pos : 1 ≤ D := Nat.le_trans (by decide : 1≤3) (Nat.le_add_left ..)
    have v := rate (R:=R) (Nat.le_refl _) rfl dh (Nat.le_refl C)
      _ _ 0 1 1 (by omega) (by omega) fit
    exact Nat.le_trans v (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_comm H]
  exact Nat.mul_le_mul (bounded ..) (by omega)

theorem compare (m t k : Nat) (l : t≤k) :
    total (fun i => separated i (k+1)) m (2^t) ≤ miss m (3*m+2) 0 1 t := by
  have move (f : Nat → Nat) (n : Nat) :
      total f m n = total (fun i => f (m+i)) 0 n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [total,ih,Nat.zero_add]
  rw [move,miss]
  apply sum_mono
  intro i
  split
  · rename_i h
    have hit : joins (2*(m+i)+1) (2*(m+i)) (k+1) = true := by
      simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq]
      refine ⟨t+1,by omega,t+1,by omega,?_⟩
      rw [run,run,show step (2*(m+i)+1) = 3*m+2+3^1*i by unfold step; split <;> omega,
        show step (2*(m+i))=m+3^0*i by unfold step; split <;> omega]
      exact h.1.symm
    simp [separated,hit]
  unfold separated
  split <;> omega

theorem cover (f : Nat → Nat) (L H C : Nat) (p : 0<L)
    (b : ∀ m, H*total f m L ≤ L*C) (N m : Nat) :
    H*total f m N ≤ (N+L)*C := by
  induction N using Nat.strongRecOn generalizing m with
  | ind N ih =>
    by_cases q : N ≤ L
    · obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le q
      have g := b m
      rw [h,split_total,Nat.mul_add] at g
      apply Nat.le_trans _ (Nat.mul_le_mul_right C (Nat.le_add_left L N))
      rw [h]; omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : L ≤ N)
    rw [split_total,Nat.mul_add,Nat.add_assoc,Nat.add_mul]
    exact Nat.add_le_add (b m) (ih r (by omega) (m+L))

/-- Upper and lower bounds for the very same unequal-time, either-neighbour
test. The upper bound actually only uses the left neighbour at equal times. -/
theorem sharp :
    ∃ C : Nat, ∀ N k, 3 ≤ k → 2^k*(8*(k+2)) ≤ N →
      N^2 ≤ 6912*k*(score N (k+1))^2 ∧
      k*(score N (k+1))^2 ≤ C*N^2 := by
  obtain ⟨A,b⟩ := block
  refine ⟨4*(2*A)^2,fun N k l big => ⟨SquareRoot.square_score N k l big,?_⟩⟩
  let H := k.sqrt
  have t : H^2 ≤ k := by rw [Nat.pow_two]; exact Nat.sqrt_le k
  have s : 2^(H^2) ≤ N := Nat.le_trans (Nat.pow_le_pow_right (by decide) t)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) big)
  have f := cover (fun i => separated i (k+1)) (2^(H^2)) H A (Nat.pow_pos (by decide))
    (fun m => Nat.le_trans (Nat.mul_le_mul_left _ (compare m _ _ t)) (b H m)) N 1
  have u : H*score N (k+1) ≤ 2*A*N := by
    rw [Nat.mul_right_comm 2 A N]
    exact Nat.le_trans f (Nat.mul_le_mul_right _ (by omega))
  have g : k ≤ 4*H^2 := by
    have j : k < (H+1)*(H+1) := Nat.lt_succ_sqrt k
    have p : H ≤ H*H := by
      by_cases q : H=0
      · omega
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.succ_mul,Nat.mul_succ] at j
    rw [Nat.pow_two]
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ g)
  rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_assoc 4,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)

end Collatz.Coupling
