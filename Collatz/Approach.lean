import Collatz.Spacing
import Collatz.Powers

namespace Collatz.Maximal
open Windows

theorem attain (D x : Nat) (p : 0<x) : ∃ t, odds x t=D := by
  induction D generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ D ih =>
    induction x using Nat.strongRecOn with
    | ind x recu =>
      by_cases c : x%2=0
      · have m : step x=x/2 := by simp [step,c]
        obtain ⟨t,h⟩ := recu (step x) (by omega) (by omega)
        exact ⟨t+1,by rw [odds,c,h,Nat.zero_add]⟩
      obtain ⟨t,h⟩ := ih (step x) (by unfold step; split <;> omega)
      exact ⟨t+1,by rw [odds,h]; omega⟩

private theorem close_twice {B a b R k : Nat} (p : 0<B) (pa : 0<a)
    (c : Close B a b) (h : B*R*a ≤ (B+1)*k*b) :
    B*R ≤ (B+3)*k := by
  have f : B*(B*R) ≤ (B+1)*((B+1)*k) := by
    apply Nat.le_of_mul_le_mul_right _ pa
    rw [Nat.mul_assoc B]
    apply Nat.le_trans (Nat.mul_le_mul_left _ h)
    rw [Nat.mul_left_comm B,Nat.mul_left_comm (B+1),Nat.mul_assoc (B+1) ((B+1)*k),Nat.mul_left_comm (B+1) ((B+1)*k)]
    exact Nat.mul_le_mul_left _ c
  apply Nat.le_of_mul_le_mul_left _ p
  apply Nat.le_trans f
  rw [← Nat.mul_assoc,← Nat.mul_assoc B]
  apply Nat.mul_le_mul_right
  rw [Nat.succ_mul,Nat.mul_succ,Nat.mul_add]
  omega

/-- Uniform in the starting point. Aim slightly below 5 so that
the positive affine correction can fit in the gap. -/
theorem target (B : Nat) (p : 0<B) :
    ∃ W, ∀ x : Nat, 5*B≤x → ∃ d≤W, ∃ r : Nat,
      (B+1)*(3^d*x) ≤ B*(2^r*5) ∧ B*(2^r*5) ≤ (B+3)*(3^d*x) := by
  obtain ⟨e,j,l,c⟩ := ratio B
  refine ⟨j*3^j,fun x h => ?_⟩
  let n := (B+1)*x
  let m := B*5
  have pm : 0<m := by unfold m; omega
  have mn : m≤n := by unfold n m; rw [Nat.succ_mul]; omega
  let r := (n/m).log2
  have le : 2^r*m≤n := (Nat.le_div_iff_mul_le pm).mp
    (Nat.log2_self_le (Nat.ne_of_gt ((Nat.le_div_iff_mul_le pm).mpr (by simpa using mn : 1*m≤n))))
  have hi : n<2^(r+1)*m := (Nat.div_lt_iff_lt_mul pm).mp Nat.lt_log2_self
  rw [Nat.pow_succ,Nat.mul_right_comm] at hi
  obtain ⟨i,u,v,w⟩ := crossing _ _ n (2^r*m) (Nat.pow_pos (by decide)) l le (by omega)
  refine ⟨j*i,Nat.mul_le_mul_left j u,e*i+r,?_⟩
  have f : (3^j)^i*n=(B+1)*(3^(j*i)*x) := by unfold n; rw [Nat.pow_mul,Nat.mul_left_comm]
  have g : (2^e)^i*(2^r*m)=B*(2^(e*i+r)*5) := by
    unfold m; rw [Nat.pow_add,Nat.pow_mul]; ac_rfl
  rw [f,g] at v w
  exact ⟨v,close_twice p (Nat.pow_pos (by decide)) c w⟩

theorem approach {x d r t A B : Nat} (o : odds x t=d)
    (b : B=6*(A+1)) (h : (B+1)*(3^d*x) ≤ B*(2^r*5))
    (l : B*(2^r*5) ≤ (B+3)*(3^d*x))
    (big : (B+1)*3^d+2*(A+1)*A < run x t) : Tight (run x t) A := by
  obtain ⟨f,g⟩ := affine_error x t
  rw [o] at f g
  have up : 2^t*run x t < 2^r*5 := by
    have m := Nat.mul_le_mul_left (B+1) g
    rw [Nat.mul_add,Nat.succ_mul (B) (2^t*run x t),
      Nat.mul_left_comm (B+1) (2^t)] at m
    have s := Nat.mul_lt_mul_of_pos_left
      (show (B+1)*3^d<run x t by omega) (Nat.two_pow_pos t)
    exact Nat.lt_of_mul_lt_mul_left (show B*(2^t*run x t)<B*(2^r*5) by omega)
  have tr : t≤r := by
    apply Nat.le_of_not_gt
    intro no
    have h5 : 5≤run x t := by
      have := Nat.le_mul_of_pos_right (B+1) (Nat.pow_pos (by decide : 0<3) : 0<3^d)
      omega
    exact Nat.not_le_of_lt up (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt no)) h5)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le tr
  rw [Nat.pow_add,Nat.mul_assoc] at up l
  have a := Nat.lt_of_mul_lt_mul_left up
  have m := Nat.le_trans l (Nat.mul_le_mul_left (B+3) f)
  rw [Nat.mul_left_comm B,Nat.mul_left_comm (B+3)] at m
  have y := Nat.le_of_mul_le_mul_left m (Nat.two_pow_pos t)
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  refine ⟨s,u,e.symm,?_⟩
  rw [e,Nat.mul_add,Nat.add_mul] at y
  rw [b,Nat.mul_assoc 6 (A+1) u] at y
  rw [Nat.mul_add]
  rw [Nat.mul_assoc 2] at big
  omega

def Near (w A D : Nat) := ∃ i, odds w i=D ∧ Tight (run w i) A

theorem syndetic (A : Nat) :
    ∃ W, ∀ w, Escapes w → ∃ N, ∀ D≥N, ∃ E, D≤E ∧ E≤D+W ∧ Near w A E := by
  let B := 6*(A+1)
  obtain ⟨W,f⟩ := target B (by unfold B; omega)
  refine ⟨W,fun w esc => ?_⟩
  obtain ⟨N,g⟩ := esc.eventually (5*B+(B+1)*3^W+2*(A+1)*A+1)
  refine ⟨N,fun D l => ?_⟩
  have pos : 0<w := Nat.lt_of_lt_of_le (by decide : 0<8) (esc.high 0)
  obtain ⟨i,o⟩ := attain D w pos
  have := odds_le w i
  have high := g i (by omega)
  obtain ⟨d,u,r,h,k⟩ := f (run w i) (by omega)
  obtain ⟨t,c⟩ := attain d _ (run_pos w i pos)
  refine ⟨D+d,by omega,by omega,i+t,by rw [odds_add,o,c],?_⟩
  rw [run_add]
  apply approach c (show B=6*(A+1) by rfl) h k
  have y := g (i+t) (by omega)
  rw [run_add] at y
  have := Nat.mul_le_mul_left (B+1) (Nat.pow_le_pow_right (by decide : 0<3) u)
  omega

/-- On every escape there are syndetically many near approaches that
cannot supply a shortcut, even if all the meeting data may be changed. -/
theorem missed (A H : Nat) :
    ∃ L, ∀ w, Escapes w → ∃ B, ∀ N≥B,
      ∃ D, N≤D ∧ D≤N+L ∧ Near w A D ∧ ¬ Success H D := by
  obtain ⟨W,h⟩ := syndetic A
  let L := seeds H*(W+1)+W
  obtain ⟨B,g⟩ := window H L
  refine ⟨L,fun w esc => ?_⟩
  obtain ⟨C,p⟩ := h w esc
  refine ⟨B+C,fun N high => ?_⟩
  have q (i : Nat) := p (N+i*(W+1)) (by omega)
  let f (i : Nat) := Classical.choose (q i)
  have s (i : Nat) : N+i*(W+1)≤f i ∧ f i≤N+i*(W+1)+W ∧ Near w A (f i) :=
    Classical.choose_spec (q i)
  apply Classical.byContradiction
  intro no
  have good (i : Nat) (u : i≤seeds H) : N≤f i ∧ f i≤N+L ∧ Success H (f i) := by
    obtain ⟨a,b,c⟩ := s i
    have := Nat.mul_le_mul_right (W+1) u
    unfold L
    refine ⟨by omega,by omega,Classical.byContradiction (fun fail => ?_)⟩
    exact no ⟨f i,by omega,by unfold L; omega,c,fail⟩
  obtain ⟨i,j,l,_,e⟩ := g N (by omega) f good
  have v := Nat.mul_le_mul_right (W+1) (show i+1≤j from l)
  rw [Nat.succ_mul] at v
  have := (s i).2.1
  have := (s j).1
  omega

end Collatz.Maximal
