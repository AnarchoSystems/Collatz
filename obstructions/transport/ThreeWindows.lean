import obstructions.transport.Persistence

/-!
Only the first pair of windows at each of three lengths is needed.
A bad orbit stays above 7, giving a stronger lower bound on its odd count.
-/
namespace Collatz.ThreeWindows
open Persistence

theorem growth (x t : Nat) (p : 0<x) (b : ¬ReachesOne x) :
    2^(3*t)*(run x t)^3 ≤ 2^(5*odds x t)*x^3 := by
  induction t generalizing x with
  | zero => simp [run,odds]
  | succ t ih =>
    have u := ih (step x) (step_pos x p) (fun h => b (.back h))
    have l : 8 ≤ x := Nat.le_of_not_gt fun h => b (small x p h)
    have v : 2^3*(step x)^3 ≤ 2^(5*(x%2))*x^3 := by
      rw [← Nat.mul_pow]
      by_cases h : x%2=0
      · rw [h,show 2*step x=x by unfold step; split <;> omega]
        simp
      rw [show x%2=1 by omega,Nat.mul_one]
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<8^3)
      rw [← Nat.mul_pow,← Nat.mul_assoc (8^3)]
      have w := Nat.pow_le_pow_left (show 8*(2*step x) ≤ 25*x by unfold step; split <;> omega) 3
      rw [Nat.mul_pow 25] at w
      exact Nat.le_trans w (Nat.mul_le_mul_right _ (by decide))
    rw [run,odds,Nat.mul_succ,Nat.pow_add,Nat.mul_add,Nat.pow_add,Nat.mul_comm (2^(3*t)),
      Nat.mul_assoc,Nat.mul_comm (2^(5*(x%2))),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ u)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm ..)) (Nat.mul_le_mul_left _ v))

theorem bias {x k : Nat} (p : 0<x) (q : x ≤ 2^k) (b : ¬ReachesOne x) (s : Nat) :
    3*s ≤ 5*odds x s + 3*k := by
  have a := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (run_pos x s p) (n:=3)))
    (Nat.le_trans (growth x s p b) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 3)))
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_comm k 3] at a
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge a (Nat.pow_lt_pow_right (by decide) h))

def charge (t x : Nat) :=
  overlap (t*2) x + overlap ((2*t)*2) x + overlap ((4*t)*2) x

theorem witness {x k t : Nat} (p : 0<x) (q : x≤2^k) (b : ¬ReachesOne x)
    (l : 12*k ≤ t) : t^2 ≤ charge t x := by
  have a (s : Nat) (h : t ≤ s) : t ≤ excess s x := by
    have := bias p q b s
    unfold excess
    omega
  have w : t ≤ excess t (run x t) ∨ t ≤ excess (2*t) (run x (2*t)) ∨
      t ≤ excess (4*t) (run x (4*t)) := by
    have g := bias p q b (4*t+4*t)
    rw [odds_add,show odds x (4*t)=odds x (2*t)+odds (run x (2*t)) (2*t) by
      rw [← odds_add,show 2*t+2*t=4*t by omega],
      show odds x (2*t)=odds x t + odds (run x t) t by rw [← odds_add,Nat.two_mul]] at g
    have := odds_le x t
    unfold excess
    omega
  have z (s : Nat) (h : t≤s) (u : t ≤ excess s (run x s)) : t^2 ≤ overlap (s*2) x := by
    simp only [overlap,Nat.mul_div_cancel _ (by decide : 0<2),score]
    exact Nat.le_min.mpr ⟨Nat.pow_le_pow_left (a s h) _,Nat.pow_le_pow_left u _⟩
  unfold charge
  rcases w with r|r|r
  · have := z t (by omega) r; omega
  · have := z (2*t) (by omega) r; omega
  · have := z (4*t) (by omega) r; omega


def flagged (n t : Nat) :=
  (List.range (2^(4*n)+1)).filter (fun x => decide (0<x ∧ t^2 ≤ charge t x))

def Test := ∀ C L : Nat, ∃ n ≥ L, ∃ t ≥ 48*n, C*(flagged n t).length < 8^n

theorem forced (no : ¬Conjecture) :
    ∃ C K : Nat, ∀ n ≥ K, ∀ t ≥ 48*n, 8^n ≤ C*(flagged n t).length := by
  obtain ⟨K,_,f⟩ := Forest.exceptions_if_false no
  refine ⟨8^K,K,fun n p t l => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
  have a : K*(2^j)^4 ≤ 2^(4*(K+j)) := by
    rw [Nat.mul_add,Nat.pow_add,← Nat.pow_mul,Nat.mul_comm j]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨xs,h,d,b⟩ := f (2^j)
  have sub : xs ⊆ flagged (K+j) t := by
    intro x hx
    obtain ⟨u,v,w⟩ := b x hx
    have q := Nat.le_trans v a
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨u,witness u q w (by omega)⟩⟩
  rw [Nat.pow_add]
  rw [← Nat.pow_mul,Nat.mul_comm j,Nat.pow_mul] at h
  exact Nat.mul_le_mul_left _ (Nat.le_trans h (d.length_le_of_subset sub))

theorem settled {x b m : Nat} (e : run x b = 1) (l : b ≤ 2*m) :
    overlap ((2*m)*2) x = 0 := by
  have u (d : Nat) : odds (run 1 d) (2*m) = m := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      match d with
      | 0 => exact tail_ones m
      | 1 =>
        have a := odds_add 1 1 (2*m)
        rw [Nat.add_comm 1,odds_add,tail_ones,show run 1 (2*m)=1 by
          clear a ih l
          induction m with
          | zero => rfl
          | succ m hm => rw [Nat.mul_succ,run_add,hm]; rfl] at a
        omega
      | d+2 =>
        rw [Nat.add_comm,run_add,show run 1 2=1 by rfl]
        exact ih d (by omega)
  have v : odds (run x (2*m)) (2*m) = m := by
    have h := u (2*m-b)
    rwa [← e,← run_add,Nat.add_sub_of_le l] at h
  simp only [overlap,Nat.mul_div_cancel _ (by decide : 0<2),score,excess,v,
    show 40*m-21*(2*m)=0 by omega]
  simp

theorem three_iff : Conjecture ↔ Test := by
  constructor
  · intro yes C L
    obtain ⟨B,h⟩ := Forest.clears yes (2^(4*L))
    let t := 2*(B+24*L+1)
    refine ⟨L,Nat.le_refl _,t,by unfold t; omega,?_⟩
    have empty : flagged L t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      simp only [flagged,List.mem_filter,List.mem_range,decide_eq_true_eq] at hx
      obtain ⟨b,l,e⟩ := Routes.within_run _ _ (h B (Nat.le_refl _) x hx.2.1 (by omega))
      have a : charge t x = 0 := by
        unfold charge t
        rw [settled e (by omega),settled e (by omega),show 4*(2*(B+24*L+1))=2*(4*(B+24*L+1)) by omega,
          settled e (by omega)]
      have := Nat.pow_pos (by unfold t; omega : 0<t) (n:=2)
      omega
    rw [empty,List.length_nil,Nat.mul_zero]
    exact Nat.pow_pos (by decide)
  · intro test
    apply Classical.byContradiction
    intro no
    obtain ⟨C,K,f⟩ := forced no
    obtain ⟨n,l,t,p,q⟩ := test C K
    exact Nat.not_lt_of_ge (f n l t p) q

end Collatz.ThreeWindows
