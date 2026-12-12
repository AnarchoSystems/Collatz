import obstructions.sparse.SparseOrbit
import obstructions.certificate.Fence

namespace Collatz.Sparse

theorem cycle_height {B x k : Nat} (abc : Diophantine.ABC 9 B)
    (px : 0<x) (pk : 0<k) (e : run x k = x) :
    x^10 ≤ (B*6^10)*2^(7*k) := by
  obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (cycle_ratio x k px pk e))
  have pd : 0<d := by have := cycle_ratio x k px pk e; omega
  have g : d*x ≤ 3^k := by
    have u := (Fence.sandwich x k).2
    rw [e,Nat.mul_add,Nat.mul_one,f,Nat.add_mul] at u
    rw [Nat.add_assoc] at u
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_add_le_add_left u)
  have h := Diophantine.powers (a:=odds x k) (t:=k) (U:=1) abc
    (by decide : 0<1) pd (by simpa using f.symm)
  simp only [Nat.mul_one,Nat.mul_pow] at h
  have bound := Nat.mul_le_mul_right (x^10) h
  rw [← Nat.mul_assoc B, Nat.mul_assoc (B*6^(9+1)),← Nat.mul_pow d] at bound
  have v := Nat.pow_le_pow_left g 10
  have z : (3^k)^10 ≤ (2^k)^9*2^(7*k) := by
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm k 10,
      show k*9+7*k=16*k by omega,Nat.pow_mul,Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^k)^9 by exact Nat.pow_pos (Nat.pow_pos (by decide)))
  apply Nat.le_trans bound
  rw [Nat.mul_left_comm ((2^k)^9)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans v z)

/-- The number of parity changes in a positive cycle must grow without
bound with its period. B bounds the period for each fixed turn budget. -/
theorem cycles {A : Nat} (abc : Diophantine.ABC 9 A) (st : Subspace) (D : Nat) :
    ∃ B, ∀ x k, 0<x → 0<k → run x k=x → turns x k ≤ D → k ≤ B := by
  obtain ⟨B,h⟩ := rises st D 4
  let L := A*6^10
  refine ⟨10*L+10*B+30,fun x k px pk e cost => ?_⟩
  have a : x≤2^(L+7*k/10+1) := by
    refine (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp ?_
    apply Nat.le_trans (cycle_height abc px pk e)
    have v := Nat.mul_le_mul_right (2^(7*k)) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=L)))
    rw [← Nat.pow_add] at v
    rw [← Nat.pow_mul]
    exact Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by omega))
  have b : x+1 ≤ 2^(L+7*k/10+1+1) := by rw [Nat.pow_succ]; omega
  have := h x 0 (x+1) _ k px (by simp) b (by simpa using cost)
  omega

theorem error_add (f g : Nat → Nat) (i j : Nat) :
    errors f g (i+j)=errors f g i+errors (fun t => f (i+t)) (fun t => g (i+t)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,errors,ih,errors.eq_2 _ _ j,Nat.add_assoc,Nat.add_assoc i j]

theorem growth (x t : Nat) : 2^t*(run x t+1) ≤ 3^t*(x+1) := by
  have g := (Fence.sandwich x t).2
  rw [Nat.mul_add _ x,Nat.mul_one]
  exact Nat.le_trans g (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (odds_le x t))) _)

theorem later_height (x M : Nat) :
    ∃ L, ∀ k ≥ L, run x k + M ≤ 2^(3*k/4) := by
  let C := x+1+M
  refine ⟨12*(C+6),fun k l => ?_⟩
  have f : 2^k*(run x k + M) ≤ 3^k*C := by
    unfold C
    rw [Nat.mul_add,Nat.mul_add (3^k)]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (growth x k))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by exact Nat.pow_pos (by decide))
  apply Nat.le_trans f
  have c := Nat.pow_le_pow_left (by decide : 3^3≤2^5) (k/3+1)
  rw [← Nat.pow_mul,← Nat.pow_mul] at c
  have h := Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (by omega : k ≤ 3*(k/3+1))) c) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C)))
  rw [← Nat.pow_add] at h
  rw [← Nat.pow_add]
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

/-- Uniform in the reference, which can even be chosen after seeing
the entire orbit. Every sufficiently late doubling interval exceeds
each fixed error budget. -/
theorem late (st : Subspace) (x M D : Nat) (p : 0<x) :
    ∃ L, ∀ k ≥ L, ∀ ref : Nat → Nat, (∀ i, ref i≤M) →
      errors (run x) ref k+D < errors (run x) ref (k+k) := by
  obtain ⟨B,h⟩ := shadowing st M D 4
  obtain ⟨L,u⟩ := later_height x M
  refine ⟨L+4*B+1,fun k l ref bound => ?_⟩
  rw [error_add _ _ k k]
  apply Nat.add_lt_add_left
  apply Nat.lt_of_not_ge
  intro small
  have e : (fun t => run x (k+t)) = run (run x k) := by
    funext t; exact run_add ..
  rw [e] at small
  have := h (run x k) (3*k/4) k _ (run_pos x k p)
    (Nat.le_trans (Nat.add_le_add_left (bound (k+0)) _) (u k (by omega)))
    (fun i => bound (k+i)) small
  omega

theorem late_turns (st : Subspace) (x D : Nat) (p : 0<x) :
    ∃ L, ∀ k ≥ L, turns x k+D < turns x (k+k) := by
  obtain ⟨L,h⟩ := late st x 1 D p
  refine ⟨L,fun k l => ?_⟩
  rw [← turn_count,← turn_count]
  exact h k l _ (fun i => by omega)

theorem mirror_late_fails (D L : Nat) :
    ∃ k ≥ L, ∃ ref : Nat → Nat, (∀ i, ref i≤10) ∧
      errors (Mirror.run 5) ref (k+k) ≤ errors (Mirror.run 5) ref k+D := by
  refine ⟨L,Nat.le_refl _,Mirror.run 5,fun i => by have := Mirror.orbit_5 i; omega,?_⟩
  rw [exact_match _ _ _ (by intros; rfl)]
  omega

end Collatz.Sparse
