import Std

/-! How much of the root can equal splitting lose to inverse corrections?
All masses are scaled by the same denominator for a finite tree. -/
namespace Collatz.Correction

variable {M : Nat} {loss : Nat → Nat}

private theorem peel (N : Nat) (xs : List Nat) (nd : xs.Nodup)
    (bound : ∀ i ∈ xs, (6*i+4)*loss i ≤ M)
    (l : N ≤ xs.length) :
    ∃ ys : List Nat, ys.Nodup ∧ (∀ i ∈ ys, (6*i+4)*loss i ≤ M) ∧
      ys.length = N ∧
      6*N*(xs.map loss).sum ≤ 6*N*(ys.map loss).sum + (xs.length-N)*M := by
  induction xs using (measure List.length).wf.induction with
  | h xs ih =>
    by_cases q : xs.length = N
    · exact ⟨xs,nd,bound,q,by simp [q]⟩
    have e : ∃ i ∈ xs, N ≤ i := by
      apply Classical.byContradiction
      intro no
      have sub : xs ⊆ List.range N := by
        intro i hi
        exact List.mem_range.mpr (Nat.lt_of_not_ge (fun a => no ⟨i,hi,a⟩))
      have := nd.length_le_of_subset sub
      rw [List.length_range] at this
      omega
    obtain ⟨i,p,b⟩ := e
    have len := List.length_erase_of_mem p
    have cost := Nat.le_trans (Nat.mul_le_mul_right (loss i)
      (show 6*N ≤ 6*i+4 by omega)) (bound i p)
    obtain ⟨ys,u,v,w,z⟩ := ih (xs.erase i) (show (xs.erase i).length < xs.length by omega)
      (nd.erase i) (fun j hj => bound j (List.erase_subset hj)) (by omega)
    refine ⟨ys,u,v,w,?_⟩
    rw [((List.perm_cons_erase p).map loss).sum_nat,List.map_cons,List.sum_cons,
      Nat.mul_add,show xs.length-N=(xs.erase i).length-N+1 by omega,Nat.succ_mul _ M]
    omega

/-- At each level the labels are the ranks i of distinct odd inputs 2i+1. -/
theorem layer (n : Nat) (xs : List Nat) (nd : xs.Nodup)
    (bound : ∀ i ∈ xs, (6*i+4)*loss i ≤ M)
    (l : xs.length = 2^n) :
    12*(xs.map loss).sum ≤ (3+2*n)*M := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simp at l
    | i :: is =>
      have : is = [] := by simpa using l
      subst is
      have := Nat.le_trans (Nat.mul_le_mul_right (loss i) (show 4 ≤ 6*i+4 by omega))
        (bound i (by simp))
      simp
      omega
  | succ n ih =>
    rw [Nat.pow_succ] at l
    obtain ⟨ys,u,v,w,z⟩ := peel (2^n) xs nd bound (by omega)
    have a := ih ys u v w
    rw [show xs.length-2^n=2^n by omega, Nat.mul_comm 6,
      Nat.mul_assoc,Nat.mul_assoc] at z
    rw [← Nat.mul_add] at z
    have := Nat.le_of_mul_le_mul_left z (Nat.pow_pos (by decide))
    rw [show 3+2*(n+1)=3+2*n+2 by omega,Nat.add_mul]
    omega

/-- If the multiplicative factor before an edge is P, take loss = P/2^a.
The incoming normalized value is P*y and the outgoing one is 3*loss*x. -/
theorem edge {a x y P i d : Nat} (branch : 2^a*y=3*x+1)
    (rank : x=2*i+1) (scale : P=2^a*d) :
    P*y=(6*i+4)*d ∧ (3*d)*x=(6*i+3)*d := by
  constructor
  · rw [scale,Nat.mul_right_comm,branch,rank,show 3*(2*i+1)+1=6*i+4 by omega]
  · rw [Nat.mul_right_comm,rank,show 3*(2*i+1)=6*i+3 by omega]

def incoming (loss : Nat → Nat) (i : Nat) := (6*i+4)*loss i
def outgoing (loss : Nat → Nat) (i : Nat) := (6*i+3)*loss i

theorem balance (xs : List Nat) (loss : Nat → Nat) :
    (xs.map (incoming loss)).sum = (xs.map (outgoing loss)).sum + (xs.map loss).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,incoming,outgoing]
    rw [show 6*i+4=6*i+3+1 by omega,Nat.succ_mul _ (loss i)]
    omega

/-- Only per-level distinctness matters. The incoming list counts each
parent twice. Even arbitrary redistribution respecting the total and the
root cap is allowed, so this includes equal splitting on a binary tree. -/
inductive Layers (M : Nat) : Nat → Nat → Prop where
  | root : Layers M 0 M
  | split {n S} (prev : Layers M n S) (xs : List Nat) (loss : Nat → Nat)
      (nd : xs.Nodup) (len : xs.length = 2^(n+1))
      (cap : ∀ i ∈ xs, incoming loss i ≤ M)
      (total : (xs.map (incoming loss)).sum = 2*S) :
      Layers M (n+1) (xs.map (outgoing loss)).sum

theorem remaining {n S : Nat} (h : Layers M n S) :
    (5*2^n + 2*n+7)*M ≤ 12*S := by
  induction h with
  | root => simp
  | @split n S prev xs loss nd len cap total ih =>
    have cost := layer (M:=M) (loss:=loss) (n+1) xs nd cap len
    rw [balance] at total
    rw [Nat.pow_succ]
    have w : 2*(5*2^n+2*n+7) = (5*(2^n*2)+2*(n+1)+7)+(3+2*(n+1)) := by omega
    have v := congrArg (· * M) w
    rw [Nat.mul_assoc,Nat.add_mul _ (3+2*(n+1))] at v
    omega

theorem survives {n S : Nat} (h : Layers M n S) : 5*2^n*M ≤ 12*S := by
  exact Nat.le_trans (Nat.mul_le_mul_right M (by omega)) (remaining h)

end Collatz.Correction
