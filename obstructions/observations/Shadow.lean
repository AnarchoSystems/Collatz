import obstructions.observations.Ceiling
import Collatz.Complement

namespace Collatz.Observation

variable {x u h s B : Nat}

theorem reflected (sum : x+u=2^h) (pu : 0<u) (l : s≤h) :
    2^s*(run x s+Mirror.run u s)=3^odds x s*2^h := by
  have e : x+u=2^s*2^(h-s) := by rw [← Nat.pow_add,Nat.add_sub_of_le l,sum]
  rw [Maximal.complement_run e pu,Maximal.complement_odds e pu,
    Nat.mul_left_comm,← Nat.pow_add,Nat.add_sub_of_le l]

theorem Full.avoid (p : 0<x) (f : Full x) (i : Nat)
    (sum : run x i+u=roof (run x i)) (pu : 0<u)
    (l : s≤(run x i).log2+1) : 1<Mirror.run u s := by
  have m := f.margin p i s
  unfold roof at sum m
  rw [← reflected sum pu l] at m
  have := Nat.lt_of_mul_lt_mul_left m
  omega

def Cross (x u : Nat) := ∃ t, 3^odds x t*(x+u) < 2^t*run x t

theorem transfer (sum : x+u=2^h) (pu : 0<u) (l : s≤h) :
    Cross x u ↔ Cross (run x s) (Mirror.run u s) := by
  have a (k : Nat) :
      3^odds x (s+k)*(x+u) < 2^(s+k)*run x (s+k) ↔
      3^odds (run x s) k*(run x s+Mirror.run u s) < 2^k*run (run x s) k := by
    rw [sum,run_add,odds_add,Nat.pow_add,Nat.pow_add,Nat.mul_comm (3^odds x s),
      Nat.mul_assoc,← reflected sum pu l,Nat.mul_left_comm,Nat.mul_assoc (2^s) (2^k)]
    exact ⟨Nat.lt_of_mul_lt_mul_left,fun h => Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _)⟩
  constructor
  · rintro ⟨t,b⟩
    have st : s≤t := by
      apply Nat.le_of_not_gt
      intro lt
      rw [sum,← reflected sum pu (by omega : t≤h)] at b
      exact Nat.not_lt_of_ge (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) b
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le st
    exact ⟨k,(a k).mp b⟩
  rintro ⟨k,b⟩
  exact ⟨s+k,(a k).mpr b⟩

theorem price (c : Cross x u) : ∃ t,
    3^odds x t*(2*u) < Centered.back x t + 3^odds x t := by
  obtain ⟨t,g⟩ := c
  have v := Centered.balance x t
  rw [Nat.mul_add] at g
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^_) 2,
    Nat.mul_left_comm (2^t) 2] at v
  refine ⟨t,?_⟩
  rw [Nat.mul_left_comm]
  omega

theorem shadow_bound (b : Centered.Bounded x B) (sum : x+u=2^h)
    (pu : 0<u) (c : Cross x u) (l : s≤h) : 2*Mirror.run u s ≤ B := by
  obtain ⟨t,w⟩ := price ((transfer sum pu l).mp c)
  have j := Nat.lt_of_lt_of_le w (Nat.add_le_add_right (b s t) _)
  rw [← Nat.succ_mul,Nat.mul_comm (B+1)] at j
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left j)

theorem shadow_repeat (b : Centered.Bounded x B) (sum : x+u=2^h)
    (pu : 0<u) (c : Cross x u) (large : B/2<h) :
    ∃ i j, i<j ∧ j≤B/2+1 ∧ Mirror.run u i=Mirror.run u j := by
  apply pigeon (B/2)
  intro s l
  have v := shadow_bound b sum pu c (show s≤h by omega)
  omega


theorem frequent_value (L : Nat) (P : Nat → Nat → Prop)
    (h : ∀ N, ∃ i≥N, ∃ u≤L, P i u) :
    ∃ u≤L, ∀ N, ∃ i≥N, P i u := by
  induction L with
  | zero =>
    refine ⟨0,Nat.le_refl _,fun N => ?_⟩
    obtain ⟨i,l,u,m,v⟩ := h N
    exact ⟨i,l,by rwa [Nat.eq_zero_of_le_zero m] at v⟩
  | succ L ih =>
    by_cases q : ∀ N, ∃ i≥N, P i (L+1)
    · exact ⟨_,Nat.le_refl _,q⟩
    simp only [Classical.not_forall,not_exists,not_and] at q
    obtain ⟨K,no⟩ := q
    have e : ∀ N, ∃ i≥N, ∃ u≤L, P i u := by
      intro N
      obtain ⟨i,l,u,m,v⟩ := h (N+K)
      have ne : u≠L+1 := fun eq => no i (by omega) (eq ▸ v)
      exact ⟨i,by omega,u,by omega,v⟩
    obtain ⟨u,l,r⟩ := ih e
    exact ⟨u,by omega,r⟩

def Visits (x u : Nat) :=
  ∀ N, ∃ i≥N, run x i+u=roof (run x i) ∧ Cross (run x i) u

theorem recurrent (p : 0<x) (b : Centered.Bounded x B)
    (nf : ¬∃ i, Full (run x i)) :
    ∃ u, 0<u ∧ 2*u≤B ∧ Visits x u := by
  let P (i u : Nat) := run x i+u=roof (run x i) ∧ Cross (run x i) u
  have g : ∀ N, ∃ i≥N, ∃ u≤B/2, P i u := by
    intro N
    have f : ¬ Full (run x N) := fun h => nf ⟨N,h⟩
    rw [full_iff (run_pos x N p)] at f
    simp only [Below,Classical.not_forall,Nat.not_le,← run_add x N] at f
    obtain ⟨j,t,v⟩ := f
    let i := N+j
    have r : run x i < roof (run x i) := Nat.lt_log2_self
    let u := roof (run x i)-run x i
    have sum : run x i+u=roof (run x i) := by unfold u; omega
    have c : Cross (run x i) u := ⟨t,by rw [sum]; exact v⟩
    have d : Centered.Bounded (run x i) B := by
      intro a k; rw [← run_add]; exact b _ _
    have w := shadow_bound d sum (by unfold u; omega) c (Nat.zero_le _)
    rw [Mirror.run] at w
    exact ⟨i,by unfold i; omega,u,by omega,sum,c⟩
  obtain ⟨u,l,a⟩ := frequent_value _ P g
  obtain ⟨i,_,e,_⟩ := a 0
  have r : run x i < roof (run x i) := Nat.lt_log2_self
  exact ⟨u,by omega,by omega,a⟩

theorem Visits.bounded (v : Visits x u) (b : Centered.Bounded x B) (s : Nat) :
    2*Mirror.run u s ≤ B := by
  have esc := Centered.escape (Centered.doubles_of_bounded b)
  obtain ⟨N,l⟩ := esc.eventually (2^s)
  obtain ⟨i,m,e,c⟩ := v N
  have r : run x i < roof (run x i) := Nat.lt_log2_self
  have g := Nat.lt_of_le_of_lt (l i m) r
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
  have d : Centered.Bounded (run x i) B := by
    intro j k; rw [← run_add]; exact b _ _
  exact shadow_bound d e (by omega) c (Nat.le_of_lt a)

theorem dichotomy (p : 0<x) (b : Centered.Bounded x B) :
    (∃ i, Full (run x i)) ∨
    ∃ u, 0<u ∧ Visits x u ∧ (∀ s, 2*Mirror.run u s ≤ B) ∧
      ∃ i j, i<j ∧ j≤B/2+1 ∧ Mirror.run u i=Mirror.run u j := by
  apply Classical.or_iff_not_imp_left.mpr
  intro nf
  obtain ⟨u,g,_,v⟩ := recurrent p b nf
  refine ⟨u,g,v,v.bounded b,pigeon _ _ ?_⟩
  intro s _
  have := v.bounded b s
  omega


theorem Visits.doubles {W : Nat} (v : Visits x u) (d : Centered.Doubles x W) :
    Centered.MirrorDoubles u W := by
  intro s
  obtain ⟨N,l⟩ := (Centered.escape d).eventually (2^(s+W))
  obtain ⟨i,m,e,_⟩ := v N
  have r : run x i < roof (run x i) := Nat.lt_log2_self
  have pu : 0<u := by omega
  have g := Nat.lt_of_le_of_lt (l i m) r
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp g
  have h (t : Nat) (lt : t≤s+W) : odds (run x i) t=Mirror.odds u t := by
    apply Maximal.complement_odds (k:=2^((run x i).log2+1-t)) _ pu
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega),e]; rfl
  have y := h (s+W) (Nat.le_refl _)
  rw [odds_add,Mirror.odds_add,h s (by omega)] at y
  rw [← Nat.add_left_cancel y,← run_add]
  exact d _

theorem control_cost (b : Centered.Bounded x B) :
    (Visits x 1 → 2≤B) ∧ (Visits x 5 → 20≤B) ∧ (Visits x 17 → 272≤B) :=
  ⟨fun v => v.bounded b 0,fun v => v.bounded b 2,fun v => v.bounded b 8⟩

end Collatz.Observation
