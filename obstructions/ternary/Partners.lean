import obstructions.ternary.Ternary
namespace Collatz.Maximal

/-- Before the first visit to 5 every odd input is at least 7. -/
theorem first_factors {x t : Nat} (hit : Mirror.run x t=5)
    (first : ∀ j<t, Mirror.run x j≠5) :
    20^Mirror.odds x t*x ≤ 7^Mirror.odds x t*(2^t*5) := by
  induction t generalizing x with
  | zero => change x=5 at hit; subst x; decide
  | succ t ih =>
    have l := floor5 (t:=0) (z:=x) (s:=t+1) hit
    have ne : x≠5 := first 0 (Nat.succ_pos _)
    have h := ih (x:=Mirror.step x) hit (fun j p => first (j+1) (by omega))
    rw [Mirror.odds,Nat.pow_succ',Nat.mul_assoc 2]
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · have eq : x=2*Mirror.step x := by unfold Mirror.step; rw [e]; simp; omega
      rw [e,Nat.zero_add]
      conv => lhs; rhs; rw [eq]
      rw [Nat.mul_left_comm,Nat.mul_left_comm _ 2 (2^t*5)]
      exact Nat.mul_le_mul_left _ h
    have g : 20*x ≤ 14*Mirror.step x := by unfold Mirror.step; rw [e]; simp; omega
    rw [e,Nat.one_add,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,
      Nat.mul_assoc (7^_),← Nat.mul_assoc 7 2]
    apply Nat.le_trans (Nat.mul_le_mul_left _ g)
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ (7*2)]
    exact Nat.mul_le_mul_left _ h

theorem trim5 {x n r : Nat} (hit : Mirror.run x (3*n+r)=5)
    (wt : Mirror.odds x (3*n+r)=2*n) :
    ∃ m≤n, Mirror.run x (3*m+r)=5 ∧ Mirror.odds x (3*m+r)=2*m ∧
      (∀ j<3*m+r, Mirror.run x j≠5) ∧ 50^m*x ≤ 49^m*(2^r*5) := by
  have least (t : Nat) (h : Mirror.run x t=5) :
      ∃ j≤t, Mirror.run x j=5 ∧ ∀ i<j, Mirror.run x i≠5 := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases a : ∃ i<t, Mirror.run x i=5
      · obtain ⟨i,u,v⟩ := a
        obtain ⟨j,l,g⟩ := ih i u v
        exact ⟨j,by omega,g⟩
      exact ⟨t,Nat.le_refl _,h,fun i l g => a ⟨i,l,g⟩⟩
  obtain ⟨j,l,h,f⟩ := least _ hit
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,Mirror.run_add,h] at hit
  obtain ⟨k,b,c⟩ := phase hit
  rw [e,Mirror.odds_add,h,c] at wt
  let m := n-k
  have eq : j=3*m+r := by unfold m; omega
  have o : Mirror.odds x j=2*m := by unfold m; omega
  refine ⟨m,by unfold m; omega,eq ▸ h,?_,?_,?_⟩
  · rwa [← eq]
  · rwa [← eq]
  have g := first_factors h f
  rw [o,eq,Nat.pow_mul,Nat.pow_mul,Nat.pow_add,Nat.pow_mul,
    Nat.mul_assoc ((2^3)^m),← Nat.mul_assoc ((7^2)^m),← Nat.mul_pow] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<8) : 0<8^m)
  rw [← Nat.mul_assoc,← Nat.mul_assoc (8^m),← Nat.mul_pow,← Nat.mul_pow,
      Nat.mul_comm 8 49]
  exact g

/-- A short trimmed mirror path forces a small ordinary iterate
within at most 2m further odd steps. -/
theorem revisit {w i r u m : Nat} (sum : u+run w i=2^r*5)
    (hit : Mirror.run u (3*m+r)=5) (wt : Mirror.odds u (3*m+r)=2*m) :
    run w (i+r) ≤ 3^(2*m)*5 ∧ odds w (i+r) ≤ odds w i + 2*m := by
  have p := floor5 (t:=0) hit
  rw [Nat.add_comm] at sum
  have e := complement_run sum (by omega)
  have f := complement_odds sum (by omega)
  rw [Nat.add_comm,Mirror.odds_add] at wt
  have l := Nat.pow_le_pow_right (by decide : 0<3) (by omega : Mirror.odds u r ≤ 2*m)
  rw [run_add,odds_add,f]
  exact ⟨Nat.le_trans (by omega : run (run w i) r ≤ 3^Mirror.odds u r*5)
    (Nat.mul_le_mul_right _ l),by omega⟩

end Collatz.Maximal
