import Collatz.Dyadic
import obstructions.ternary.Excess

namespace Collatz.Maximal

theorem decay (m : Nat) : (49+m)*49^m ≤ 49*50^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm,← Nat.mul_assoc 49]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 50 ih)
    rw [Nat.mul_right_comm (49+m)]
    exact Nat.mul_le_mul_right _ (by omega)

def Observation (w D : Nat) :=
  ∃ i r u m, odds w i=D ∧ u+run w i=2^r*5 ∧
    Mirror.run u (3*m+r)=5 ∧ Mirror.odds u (3*m+r)=2*m ∧
    50^m*u≤49^m*(2^r*5)

theorem eventually_tight {w : Nat} (esc : Escapes w) (A : Nat) :
    ∃ B, ∀ D≥B, Observation w D → ∃ i, odds w i=D ∧ Tight (run w i) A := by
  let K := 2*(A+1)
  let M := 49*K
  obtain ⟨B,h⟩ := esc.eventually (3^(2*M)*5 + K*A + 1)
  refine ⟨B,fun D l obs => ?_⟩
  obtain ⟨i,r,u,m,o,sum,hit,wt,b⟩ := obs
  have t := odds_le w i
  have big := h i (by omega)
  have f := h (i+r) (by omega)
  have g := (revisit sum hit wt).1
  have mm : M≤m := by
    apply Nat.le_of_not_gt
    intro low
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2*m≤2*M)
    omega
  have p : K*49^m ≤ 50^m := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<49)
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by unfold M at mm; omega)) (decay m)
  have y : K*u ≤ 2^r*5 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<49) : 0<49^m)
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ p) b
  refine ⟨i,o,r,u,by omega,?_⟩
  unfold K at big y
  rw [Nat.mul_assoc] at big y
  rw [Nat.mul_add]
  omega

theorem spaced {w : Nat} (esc : Escapes w) (L : Nat) :
    ∃ B, ∀ D≥B, ∀ E>D, Observation w D → Observation w E → D+L<E := by
  obtain ⟨B,h⟩ := eventually_tight esc (3^L)
  refine ⟨B,fun D l E g a b => ?_⟩
  obtain ⟨i,u,p⟩ := h D l a
  obtain ⟨j,v,q⟩ := h E (by omega) b
  have m : i≤j := by
    apply Nat.le_of_not_gt
    intro no
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt no)
    rw [e,odds_add] at u
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [odds_add] at v
  rw [run_add] at q
  have := tight_gap p q (by omega)
  omega

def Success (H D : Nat) :=
  ∃ x k n z s : Nat, 3^D ∣ x ∧ x+5=2^(3*n)*k ∧
    22≤k ∧ z<x ∧ run z s=run x (3*n) ∧ odds z s≤2*n+D+H

def Supports (H w D : Nat) := 0<w ∧ Observation w D ∧
  ∃ i, odds w i=D ∧ 2^i<3^(D+H)

def seeds (H : Nat) := (5*3^H-1)/2^H

theorem support {H D : Nat} (d : 0<D) (a : Success H D) :
    ∃ w≤seeds H, Supports H w D := by
  obtain ⟨x,k,n,z,s,dv,hx,big,p,m,o⟩ := a
  obtain ⟨w,i,r,u,b,h,pw,hl,sz,cnt,g,q⟩ := partner_from_meeting hx big d dv p m o
  refine ⟨w,?_,pw,⟨i,r,u,b,cnt,q⟩,i,cnt,?_⟩
  · have l : 2^H*w<5*3^H := by
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm,← Nat.mul_assoc 5]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right sz (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos H)).mpr
    rw [Nat.mul_comm]; omega
  rw [Nat.pow_add]
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) hl))
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r))) g

theorem uniform_spacing (H L W : Nat) :
    ∃ B, ∀ w≤W, ∀ D≥B, ∀ E>D, Supports H w D → Supports H w E → D+L<E := by
  induction W with
  | zero => exact ⟨0,fun w u _ _ _ _ a => by have := a.1; omega⟩
  | succ W ih =>
    obtain ⟨B,h⟩ := ih
    by_cases c : Escapes (W+1)
    · obtain ⟨A,f⟩ := spaced c L
      refine ⟨A+B,fun w l D m E p a b => ?_⟩
      rcases Nat.eq_or_lt_of_le l with rfl|u
      · exact f D (by omega) E p a.2.1 b.2.1
      exact h w (by omega) D (by omega) E p a b
    have rr : ∃ i j, i<j ∧ run (W+1) i=run (W+1) j := by
      apply Classical.byContradiction
      intro no
      exact c (fun i j l e => no ⟨i,j,l,e⟩)
    obtain ⟨i,j,l,e⟩ := rr
    obtain ⟨A,f⟩ := repeat_bound _ _ _ l e
    refine ⟨B+3^H*(3*A*A),fun w u D m E p a b => ?_⟩
    rcases Nat.eq_or_lt_of_le u with rfl|v
    · obtain ⟨t,cnt,cost⟩ := a.2.2
      have := bounded_seed a.1 cnt cost f
      omega
    exact h w (by omega) D (by omega) E p a b

/-- In any fixed-width window sufficiently far out, even allowing all
the starting data to vary, there is at most one success per possible seed. -/
theorem window (H L : Nat) :
    ∃ B, ∀ N≥B, ∀ f : Nat → Nat,
      (∀ i≤seeds H, N≤f i ∧ f i≤N+L ∧ Success H (f i)) →
      ∃ i j, i<j ∧ j≤seeds H ∧ f i=f j := by
  obtain ⟨B,h⟩ := uniform_spacing H L (seeds H)
  refine ⟨B+1,fun N p f a => ?_⟩
  have b (i : Nat) : ∃ w, i≤seeds H → w≤seeds H ∧ Supports H w (f i) := by
    by_cases c : i≤seeds H
    · obtain ⟨u,_,s⟩ := a i c
      obtain ⟨w,l,m⟩ := support (by omega) s
      exact ⟨w,fun _ => ⟨l,m⟩⟩
    exact ⟨0,fun l => False.elim (c l)⟩
  let g (i : Nat) := Classical.choose (b i)
  have z (i : Nat) (u : i≤seeds H) : g i≤seeds H ∧ Supports H (g i) (f i) :=
    Classical.choose_spec (b i) u
  have pos := (z 0 (Nat.zero_le _)).2.1
  have low := (z 0 (Nat.zero_le _)).1
  obtain ⟨i,j,l,m,e⟩ := pigeon (seeds H-1) (fun i => g i-1)
    (fun i u => by have := (z i (by omega)).1; omega)
  obtain ⟨r,s,_⟩ := a i (by omega)
  obtain ⟨t,u,_⟩ := a j (by omega)
  obtain ⟨v,x⟩ := z i (by omega)
  obtain ⟨_,y⟩ := z j (by omega)
  have gi := x.1
  have gj := y.1
  rw [show g j=g i by omega] at y
  refine ⟨i,j,l,by omega,?_⟩
  rcases Nat.lt_trichotomy (f i) (f j) with c|c|c
  · have := h _ v _ (by omega : B≤f i) _ c x y
    omega
  · exact c
  have := h _ v _ (by omega : B≤f j) _ c y x
  omega

end Collatz.Maximal
