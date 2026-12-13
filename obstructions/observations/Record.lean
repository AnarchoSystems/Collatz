import obstructions.observations.OddWindows

namespace Collatz.Observation

def jump (x t : Nat) := clock x t - x.log2

def Over (x t : Nat) := 2*3^odds x t < 2^jump x t

def Critical (x t : Nat) :=
  Over x t ∧ ∀ i s, i+s≤t → s<t → ¬ Over (run x i) s

variable {x t i j : Nat}

theorem clock_eq (px : 0<x) (s : Nat) : clock x s=x.log2+jump x s := by
  have v := Nat.log2_self_le (Nat.ne_of_gt px)
  have f : 2^x.log2 < 2^(clock x s+1) := by
    unfold clock
    rw [Nat.add_assoc,Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans v (Factors.backward x s))
      (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos s))
  have g : x.log2≤clock x s := Nat.le_of_not_gt (fun z =>
    Nat.not_le_of_lt f (Nat.pow_le_pow_right (by decide) z))
  unfold jump; omega

theorem jump_add (px : 0<x) (a b : Nat) :
    jump x (a+b)=jump x a+jump (run x a) b := by
  have e := clock_eq px (a+b)
  have u := clock_eq px a
  have v := clock_eq (run_pos x a px) b
  unfold clock at *
  rw [run_add] at e
  omega

theorem clock_pair (px : 0<x) (b : i+j≤t) :
    edge x t (i+j)*3^odds (run x i) j = edge x t i*2^jump (run x i) j := by
  have c : clock x (i+j)=clock x i+jump (run x i) j := by
    rw [clock_eq px,clock_eq px i,jump_add px,Nat.add_assoc]
  have v : t-odds x (i+j)+odds (run x i) j=t-odds x i := by
    have := odds_le x (i+j)
    rw [odds_add] at *
    omega
  unfold edge
  rw [Nat.mul_assoc,← Nat.pow_add,v,c,Nat.pow_add,Nat.mul_right_comm]

theorem over_iff (px : 0<x) (b : i+j≤t) :
    Over (run x i) j ↔ 2*edge x t i < edge x t (i+j) := by
  have pe : 0<edge x t i := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have h := clock_pair px b
  have pd : 0<3^odds (run x i) j := Nat.pow_pos (by decide)
  have rw₁ (u v : Nat) : u<v ↔ edge x t i*u<edge x t i*v :=
    ⟨fun l => Nat.mul_lt_mul_of_pos_left l pe,Nat.lt_of_mul_lt_mul_left⟩
  unfold Over
  rw [rw₁,← h,← Nat.mul_assoc,Nat.mul_comm (edge x t i) 2]
  exact ⟨Nat.lt_of_mul_lt_mul_right,fun l => Nat.mul_lt_mul_of_pos_right l pd⟩

theorem not_liftable (px : 0<x) (bad : Over x t) : ¬Liftable x t := by
  intro l
  have h := (over_iff px (show 0+t≤t by omega)).mp (by simpa [run] using bad)
  rw [Nat.zero_add] at h
  exact Nat.not_le_of_lt h (Nat.le_of_lt ((liftable_iff px).mp l _ (Nat.le_refl _) 0 (Nat.zero_le _)))

theorem cycle_over (px : 0<x) (pt : 0<t) (cyc : run x t=x) :
    ∃ k, Over x k := by
  let r := 3^odds x t
  have c : r<2^t := cycle_ratio _ _ px pt cyc
  have p : 0<r := Nat.pow_pos (by decide)
  have g := amplify r (2^t) (r+1) c
  have u := Nat.mul_lt_mul_of_pos_right (show r*2<r+(r+1) by omega)
    (Nat.pow_pos p : 0<r^(r+1))
  rw [Nat.mul_assoc] at u
  have h := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le u g)
  refine ⟨t*(r+1),?_⟩
  unfold Over jump clock
  rw [run_cycle _ _ _ cyc,cycle_odds _ _ _ cyc,Nat.add_sub_cancel,Nat.pow_mul,Nat.pow_mul]
  exact h

theorem extract (h : Over x t) : ∃ i s, i+s≤t ∧ Critical (run x i) s := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    by_cases c : ∃ i s, i+s≤t ∧ s<t ∧ Over (run x i) s
    · obtain ⟨i,s,l,u,v⟩ := c
      obtain ⟨a,b,e,f⟩ := ih s u v
      exact ⟨i+a,b,by omega,by rwa [run_add]⟩
    exact ⟨0,t,by omega,h,fun i s l u v => c ⟨i,s,l,u,v⟩⟩

theorem proper (px : 0<x) (c : Critical x t)
    (b : i+j≤t) (l : j<t) :
    2^jump (run x i) j < 2*3^odds (run x i) j := by
  have v := c.2 i j b l
  have ne := boundary_ne px b (Nat.le_trans (Nat.le_add_right ..) b : i≤t)
  have pd : 0<3^odds (run x i) j := Nat.pow_pos (by decide)
  apply Nat.lt_of_le_of_ne (Nat.le_of_not_gt v)
  intro e
  have h := clock_pair px b
  rw [e,← Nat.mul_assoc,Nat.mul_comm (edge x t i) 2] at h
  exact ne (Nat.eq_of_mul_eq_mul_right pd h)

theorem cut (px : 0<x) (c : Critical x t) (u : 0<i) (l : i<t) :
    3^odds x i < 2^jump x i ∧ 2^jump x i < 2*3^odds x i ∧
    2^jump x t*3^odds x i < 2*2^jump x i*3^odds x t := by
  have e : 2^jump x i < 2*3^odds x i := proper (i:=0) px c (by omega) l
  refine ⟨?_,e,?_⟩ <;> obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  · have f := proper px c (Nat.le_refl (i+j)) (by omega : j<i+j)
    have h := c.1
    unfold Over at h
    rw [odds_add,jump_add px,Nat.pow_add,Nat.pow_add,Nat.mul_left_comm 2] at h
    apply Nat.lt_of_mul_lt_mul_right
    exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left f (Nat.pow_pos (by decide))) h
  have f := proper px c (Nat.le_refl (i+j)) (by omega : j<i+j)
  rw [odds_add,jump_add px,Nat.pow_add,Nat.pow_add]
  have z := Nat.mul_lt_mul_of_pos_left f (Nat.mul_pos (Nat.two_pow_pos (jump x i))
    (Nat.pow_pos (by decide) : 0<3^odds x i))
  rw [Nat.mul_right_comm,show 2*2^jump x i*(3^odds x i*3^odds (run x i) j)=
    2^jump x i*3^odds x i*(2*3^odds (run x i) j) by ac_rfl]
  exact z

theorem intermediate {d : Nat} (p : 0<d) (l : d<odds x t) :
    ∃ i, 0<i ∧ i<t ∧ odds x i=d := by
  induction t with
  | zero => simp [odds] at l
  | succ t ih =>
    rw [odds_add] at l
    have := odds_le (run x t) 1
    by_cases h : d<odds x t
    · obtain ⟨i,b,u,v⟩ := ih h
      exact ⟨i,b,by omega,v⟩
    have := odds_le x t
    exact ⟨t,by omega,by omega,by omega⟩

/-- The upper approximation beats every smaller positive denominator
in multiplicative error, by exact integer comparisons. -/
def Record (d r : Nat) :=
  3^d<2^r ∧ ∀ e, 0<e → e<d → ∀ b : Nat, 3^e<2^b → 2^r*3^e<2^b*3^d

theorem best (px : 0<x) (c : Critical x t) :
    ∃ r, jump x t=r+1 ∧ Record (odds x t) r := by
  have p := c.1
  unfold Over at p
  cases h : jump x t with
  | zero => rw [h,Nat.pow_zero] at p; have := Nat.pow_pos (by decide : 0<3) (n:=odds x t); omega
  | succ r =>
    rw [h,Nat.pow_succ'] at p
    refine ⟨r,rfl,Nat.lt_of_mul_lt_mul_left p,fun e u l b m => ?_⟩
    obtain ⟨i,f,g,q⟩ := intermediate u l
    obtain ⟨_,v,w⟩ := cut px c f g
    rw [q] at v
    rw [h,Nat.pow_succ',q, Nat.mul_assoc,Nat.mul_assoc] at w
    have le : jump x i≤b := by
      apply Nat.le_of_not_gt
      intro no
      have z := Nat.pow_le_pow_right (by decide : 0<2) (by omega : b+1≤jump x i)
      rw [Nat.pow_succ'] at z
      omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left w)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))

theorem cycle_record (px : 0<x) (pt : 0<t) (cyc : run x t=x) (bad : ¬ ReachesOne x) :
    ∃ i s r, Critical (run x i) s ∧ 306≤odds (run x i) s ∧
      jump (run x i) s=r+1 ∧ Record (odds (run x i) s) r := by
  obtain ⟨k,h⟩ := cycle_over px pt cyc
  obtain ⟨i,s,_,c⟩ := extract h
  obtain ⟨r,e,v⟩ := best (run_pos x i px) c
  refine ⟨i,s,r,c,?_,e,v⟩
  apply Nat.le_of_not_gt
  intro small
  exact not_liftable (run_pos x i px) c.1 (counterexample px bad i s (by omega))

theorem forward_ratio (px : 0<x) (s : Nat) :
    3^odds x s < 2*2^jump x s := by
  obtain ⟨k,e,_⟩ := cycle_eq x s
  have v := Nat.mul_le_mul_right (3^odds x s) (Nat.log2_self_le (Nat.ne_of_gt px))
  rw [Nat.mul_comm x] at v
  have m := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=run x s)) (Nat.two_pow_pos s)
  rw [← Nat.pow_add,← Nat.add_assoc,← clock,clock_eq px,Nat.pow_succ',Nat.pow_add,
    Nat.mul_left_comm 2] at m
  apply Nat.lt_of_mul_lt_mul_left (a:=2^x.log2)
  omega

theorem window_iff (px : 0<x) :
    Liftable x t ↔ ∀ i s, i+s≤t → ¬ Over (run x i) s := by
  rw [liftable_iff px]
  constructor
  · intro f i s b bad
    exact Nat.not_le_of_lt ((over_iff px b).mp bad)
      (Nat.le_of_lt (f _ b _ (by omega)))
  intro h i l j u
  rcases Nat.le_total j i with a|a
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt (fun z => h j s l ((over_iff px l).mpr z)))
      (boundary_ne px l u)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le a
  have f := Nat.mul_lt_mul_of_pos_left (forward_ratio (run_pos x i px) s)
    (show 0<edge x t i from Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide)))
  rw [Nat.mul_left_comm _ 2,← clock_pair px u,← Nat.mul_assoc 2] at f
  exact Nat.lt_of_mul_lt_mul_right f

end Collatz.Observation
