import obstructions.density.TopBit

/-!
Count distinct endpoints involved in highest-bit conflicts without
assuming an external density theorem.
-/
namespace Collatz.Distinct
open TopBit Compression Boundaries

def back (y : Nat) : Nat → List Nat
  | 0 => [y]
  | t+1 => back (2*y) t ++ if y%3=2 then back ((2*y-1)/3) t else []

theorem covered (x t : Nat) : x ∈ back (run x t) t := by
  induction t with
  | zero => simp [back,run]
  | succ t ih =>
    rw [run_add x t,run,run,back,List.mem_append]
    by_cases h : run x t %2 = 0
    · left
      rwa [show 2*step (run x t)=run x t by unfold step; split <;> omega]
    · right
      rw [ite_eq_left (show step (run x t)%3=2 by unfold step; split <;> omega),
        show (2*step (run x t)-1)/3=run x t by unfold step; split <;> omega]
      exact ih

theorem cycle (t y j : Nat) :
    (back (y+3^t*j) t).length = (back y t).length := by
  induction t generalizing y j with
  | zero => rfl
  | succ t ih =>
    rw [back,back,List.length_append,List.length_append,Nat.pow_succ]
    have a : 2*(y+3^t*3*j)=2*y+3^t*(2*3*j) := by grind
    rw [a,ih,show (y+3^t*3*j)%3=y%3 by rw [Nat.mul_right_comm]; omega]
    split
    · rename_i h
      rw [← a,show (2*(y+3^t*3*j)-1)/3=(2*y-1)/3+3^t*(2*j) by
        rw [a,show 3^t*(2*3*j)=3^t*(2*j)*3 by ac_rfl]
        omega,ih]
    · rfl

theorem four (y : Nat) : (back y 4).length ≤ 7 := by
  have check : ∀ i : Fin 81, (back i.val 4).length ≤ 7 := by decide +kernel
  have h := cycle 4 (y%81) (y/81)
  change (back (y%81+81*(y/81)) 4).length = _ at h
  rw [Nat.mod_add_div] at h
  rw [h]
  exact check ⟨y%81,Nat.mod_lt _ (by decide)⟩


theorem compose {k B : Nat} (h : ∀ y, (back y k).length ≤ B) (t y : Nat) :
    (back y (k+t)).length ≤ (back y t).length*B := by
  induction t generalizing y with
  | zero => simpa [back] using h y
  | succ t ih =>
    rw [← Nat.add_assoc,back,back.eq_2 y t,List.length_append,List.length_append,Nat.add_mul]
    split
    · exact Nat.add_le_add (ih _) (ih _)
    · simpa using ih (2*y)

theorem tree (n y : Nat) : (back y (4*n)).length ≤ 7^n := by
  induction n generalizing y with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_succ']
    exact Nat.le_trans (compose ih 4 y) (Nat.mul_le_mul_right _ (four y))

theorem cover_bound (k B : Nat) (h : ∀ y, (back y k).length ≤ B)
    (ys : List Nat) (c : ∀ x < 2^k, color x ≠ color (x+2^k) → run x k ∈ ys) :
    flips k ≤ ys.length * B := by
  let f (x : Nat) := decide (color x ≠ color (x+2^k))
  have a (n : Nat) : total (flipCost k) 0 n = ((List.range n).filter f).length := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih,Nat.zero_add,List.range_succ,List.filter_append,List.length_append]
      by_cases e : color n = color (n+2^k) <;> simp [flipCost,diff,f,e]
  let g (y : Nat) := back y k
  have b (zs : List Nat) : (zs.flatMap g).length ≤ zs.length*B := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (h z)
  unfold flips
  rw [a]
  refine Nat.le_trans ?_ (b ys)
  apply (List.nodup_range.sublist (List.filter_sublist ..)).length_le_of_subset
  intro x hx
  obtain ⟨l,d⟩ := List.mem_filter.mp hx
  exact List.mem_flatMap.mpr ⟨run x k,c x (List.mem_range.mp l) (of_decide_eq_true d),covered x k⟩

theorem row (no : ¬ Conjecture) :
    ∃ C : Nat, ∀ k s, 0<s → C*s^4 ≤ 2^k →
      2*s^3 ≤ k*(3*flips k+flips (k+1)) := by
  obtain ⟨D,p,h⟩ := Routes.two_basins no 0 1 1 (by decide) (by decide)
  refine ⟨3*D,fun k s u l => ?_⟩
  have pos := Nat.mul_pos p (Nat.pow_pos u (n:=4))
  rw [Nat.mul_assoc] at l
  have a (x : Nat) : s^3 ≤ total (fun y => diff (low k x) (low k y)) 0 (2^k) := by
    obtain ⟨xs,n,d,g⟩ := h s (D*s^4) u (Nat.le_refl _) (low k x = false)
    have small (y) (hy : y ∈ xs) : y < 2^k := by
      have := (g y hy).1.2
      omega
    refine Nat.le_trans n (Nat.le_trans ?_ (sum_total xs _ _ d small))
    suffices ∀ ys : List Nat, ys ⊆ xs →
        ys.length ≤ (ys.map fun y => diff (low k x) (low k y)).sum from this xs (fun _ z => z)
    intro ys sub
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy := sub (show y ∈ y::ys by simp)
      have e : diff (low k x) (low k y) = 1 := by
        have b := (g y hy).2.2
        rw [show low k y = color y by rw [low,Nat.mod_eq_of_lt (small y hy)]]
        cases w : low k x <;> simp [diff,color,b,w]
      rw [List.length_cons,List.map_cons,List.sum_cons,e,Nat.add_comm]
      exact Nat.add_le_add_left (ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))) _
  have g := sum_mono 0 (2^k) a
  rw [sum_constant,← independent] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=k))
  rw [Nat.mul_left_comm (2^k) 2]
  refine Nat.le_trans (Nat.mul_le_mul_left 2 g) (Nat.le_trans (path k k) ?_)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (one k)) (Nat.le_of_eq (by ac_rfl))


def Covers (n : Nat) (ys : List Nat) :=
  ∀ k, (k=4*n ∨ k=4*n+1) → ∀ x < 2^k, color x ≠ color (x+2^k) → run x k ∈ ys

theorem upper (n : Nat) (ys : List Nat) (c : Covers n ys) :
    3*flips (4*n)+flips (4*n+1) ≤ 5*(ys.length*7^n) := by
  have a := cover_bound _ _ (tree n) ys (c _ (.inl rfl))
  have b (y : Nat) : (back y (4*n+1)).length ≤ 2*7^n := by
    refine Nat.le_trans (compose (tree n) 1 y) (Nat.mul_le_mul_right _ ?_)
    rw [back,List.length_append]
    split <;> simp [back]
  have z := cover_bound _ _ b ys (c _ (.inr rfl))
  rw [Nat.mul_left_comm ys.length] at z
  omega

theorem growth (n : Nat) : n*2^(n/16)*7^n ≤ 16*8^n := by
  let j := n/16
  have b : n ≤ 16*2^j := by
    have := Nat.lt_two_pow_self (n:=j)
    unfold j at *
    omega
  have g : 2^(j+j)*7^n ≤ 8^n := by
    obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show 8*(j+j) ≤ n by unfold j; omega)
    rw [e,Nat.pow_add 7,Nat.pow_add 8,Nat.pow_mul 7,Nat.pow_mul 8,← Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  rw [Nat.pow_add] at g
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)) ?_
  rw [Nat.mul_assoc 16,Nat.mul_assoc 16]
  exact Nat.mul_le_mul_left _ g

theorem distinct (no : ¬ Conjecture) :
    ∃ C K : Nat, ∀ n ≥ K, ∀ ys, Covers n ys → 2^(n/16) ≤ C*ys.length := by
  obtain ⟨K,h⟩ := row no
  refine ⟨8^K*4*5*16,K,fun n p ys c => ?_⟩
  have a : 8^n ≤ 8^K*(4*n*(5*(ys.length*7^n))) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le p
    have b : K*(2^m)^4 ≤ 2^(4*(K+m)) := by
      rw [Nat.mul_add,Nat.pow_add,← Nat.pow_mul,Nat.mul_comm m]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (by omega))))
    have z := Nat.le_trans (h _ _ (Nat.pow_pos (by decide)) b) (Nat.mul_le_mul_left _ (upper _ _ c))
    rw [Nat.pow_add]
    apply Nat.mul_le_mul_left
    have w : (2^m)^3 = 8^m := by rw [← Nat.pow_mul,Nat.mul_comm m,Nat.pow_mul]
    rw [w] at z
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<8) (n:=n))
  refine Nat.le_trans (Nat.mul_le_mul_right _ a) ?_
  have w := Nat.mul_le_mul_left (8^K*4*5*ys.length) (growth n)
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at w ⊢
  exact w


/-- The exception list stores the lower endpoint, regardless of odd count. -/
def Test := ∀ K : Nat, ∃ n ≥ K, ∃ (T : Nat) (ys : List Nat), ys.length ≤ 2^(n/32) ∧
  ∀ k, (k=4*n ∨ k=4*n+1) → ∀ x < 2^k, run x k ∉ ys → meet k T x = true

theorem distinct_iff : Conjecture ↔ Test := by
  constructor
  · intro yes K
    obtain ⟨A,u⟩ := eventual yes (4*K)
    obtain ⟨B,v⟩ := eventual yes (4*K+1)
    refine ⟨K,Nat.le_refl _,A+B,[0],Nat.pow_pos (by decide),?_⟩
    intro k which x small pos
    have p : 0<x := by
      by_cases w : x=0
      · subst x
        have z : run 0 k=0 := by
          clear which pos small
          induction k with
          | zero => rfl
          | succ k ih => rw [run,show step 0=0 by rfl,ih]
        simp [z] at pos
      omega
    rcases which with rfl|rfl
    · exact u _ (by omega) x p small
    · exact v _ (by omega) x p small
  · intro test
    apply Classical.byContradiction
    intro no
    obtain ⟨C,K,f⟩ := distinct no
    obtain ⟨n,l,T,ys,a,b⟩ := test (K+32*C)
    have c : Covers n ys := by
      intro k which x small different
      apply Classical.byContradiction
      intro e
      have m := join_color (b k which x small e)
      have w := affine x 1 k
      simp only [Nat.mul_one] at w
      rw [← w,invariant,invariant] at m
      exact different m
    have d := Nat.le_trans (f n (by omega) ys c) (Nat.mul_le_mul_left C a)
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show C+n/32 ≤ n/16 by omega)
    rw [Nat.pow_add] at v
    exact Nat.not_lt_of_ge (Nat.le_trans v d)
      (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by decide)))

end Collatz.Distinct
