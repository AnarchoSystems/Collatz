import Collatz.Dyadic
import obstructions.observations.Observation

namespace Collatz.Observation

/-- All observed heights are shifted by the same number of bits. -/
def Shift (x y t K : Nat) :=
  ∀ i≤t, (run y i).log2=(run x i).log2+K

def Liftable (x t : Nat) := ∀ B, ∃ K≥B, ∃ y>0, Shift x y t K

def clock (x i : Nat) := i+(run x i).log2
def edge (x t i : Nat) := 2^clock x i * 3^(t-odds x i)
def center (x t i : Nat) := 2^i*run x i * 3^(t-odds x i)
def Fits (x t : Nat) := ∀ i≤t, ∀ j≤t, edge x t i < 2*edge x t j

variable {x y t i j K : Nat}

theorem shift_residue (px : 0<x) (py : 0<y) (h : Shift x y t K) :
    x%2^t=y%2^t := by
  have e : Factors.block x t=Factors.block y t := by
    induction t generalizing x y with
    | zero => rfl
    | succ t ih =>
      have u : y.log2=x.log2+K := h 0 (Nat.zero_le _)
      have v : (step y).log2=(step x).log2+K := h 1 (by omega)
      have := down px
      have := down py
      rw [Factors.block,Factors.block,show x%2=y%2 by omega,
        ih (step_pos x px) (step_pos y py) (fun i l => h (i+1) (by omega))]
  rcases Nat.le_total x y with l|l
  · obtain ⟨j,d⟩ := Factors.divides l e
    rw [show y=x+2^t*j by omega,Nat.add_mul_mod_self_left]
  obtain ⟨j,d⟩ := Factors.divides l e.symm
  rw [show x=y+2^t*j by omega,Nat.add_mul_mod_self_left]

theorem same_clock (px : 0<x) (o : odds x i=odds x j) : clock x i=clock x j := by
  have aux (a b : Nat) (u : a≤b) (h : odds x a=odds x b) : clock x a=clock x b := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc,odds_add] at h
      have f := odds_add x a d
      have p := run_pos x (a+d) px
      have z : run x (a+d)%2=0 := by
        simp only [odds] at h
        omega
      have s : step (run x (a+d))=run x (a+d)/2 := by simp [step,z]
      have r : (run x (a+d)).log2 = 1+(step (run x (a+d))).log2 := by
        have g := highScale (b:=1) (r:=0) (by decide) (step_pos _ p)
        rw [show 0+step (run x (a+d))*2^1=run x (a+d) by omega] at g
        omega
      rw [ih (by omega) (by omega)]
      unfold clock
      rw [← Nat.add_assoc a d 1,run_add x (a+d) 1]
      change _ = _ + (step (run x (a+d))).log2
      omega
  rcases Nat.le_total i j with l|l
  · exact aux i j l o
  exact (aux j i l o.symm).symm

theorem boundary_ne (px : 0<x) (l : i≤t) (u : j≤t) :
    edge x t i ≠ 2*edge x t j := by
  intro e
  unfold edge at e
  rw [← Nat.mul_assoc,← Nat.pow_succ'] at e
  obtain ⟨a,b⟩ := strip_unique _ _ _ _ (odd_pow _) (odd_pow _) e
  have g := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq b)
  have f := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp (Nat.le_of_eq b.symm)
  have := odds_le x i
  have := odds_le x j
  have := same_clock px (by omega : odds x i=odds x j)
  omega

theorem add_center (x t i j : Nat) (l : i≤t) :
    center (x+2^t*j) t i = center x t i + 2^t*3^t*j := by
  have v := Nat.add_sub_of_le l
  have u := Nat.add_sub_of_le (Nat.le_trans (odds_le x i) l)
  have f : 2^t*j=2^i*(2^(t-i)*j) := by rw [← Nat.mul_assoc,← Nat.pow_add,v]
  unfold center
  rw [f,extension,affine,Nat.mul_add,Nat.add_mul]
  congr 1
  calc
    _ = (2^i*2^(t-i))*(3^odds x i*3^(t-odds x i))*j := by ac_rfl
    _ = _ := by rw [← Nat.pow_add,← Nat.pow_add,v,u]

theorem band (py : 0<y) (eq : x%2^t=y%2^t) (l : i≤t) :
    (run y i).log2=(run x i).log2+K ↔
    edge x t i*2^K ≤ center y t i ∧ center y t i<2*edge x t i*2^K := by
  have f : odds x i=odds y i := by rw [weight x,weight y,weaken eq l]
  rw [Nat.log2_eq_iff (Nat.ne_of_gt (run_pos y i py))]
  unfold edge clock center
  rw [f,Nat.pow_succ',Nat.pow_add 2 i,Nat.pow_add 2 (run x i).log2]
  let c := 2^i*3^(t-odds y i)
  have p : 0<c := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have el (a b : Nat) : a≤b ↔ c*a≤c*b := ⟨Nat.mul_le_mul_left _, fun h => Nat.le_of_mul_le_mul_left h p⟩
  have lt (a b : Nat) : a<b ↔ c*a<c*b := ⟨fun h => Nat.mul_lt_mul_of_pos_left h p, Nat.lt_of_mul_lt_mul_left⟩
  rw [el,lt]
  unfold c
  apply Iff.of_eq
  congr 2 <;> ac_rfl

theorem peak (f : Nat → Nat) (t : Nat) :
    ∃ m≤t, ∀ i≤t, f i≤f m := by
  induction t with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ t ih =>
    obtain ⟨m,l,h⟩ := ih
    rcases Nat.le_total (f (t+1)) (f m) with a|a
    · refine ⟨m,by omega,fun i u => ?_⟩
      rcases Nat.eq_or_lt_of_le u with rfl|b
      · exact a
      exact h i (by omega)
    refine ⟨t+1,Nat.le_refl _,fun i u => ?_⟩
    rcases Nat.eq_or_lt_of_le u with rfl|b
    · exact Nat.le_refl _
    exact Nat.le_trans (h i (by omega)) a

theorem limit_shift (px : 0<x) (py : 0<y) (pk : 0<K) (h : Shift x y t K)
    (l : i≤t) (u : j≤t) (bad : 2*edge x t j < edge x t i) :
    2^K < center x t i := by
  have eq := shift_residue px py h
  have v : y.log2=x.log2+K := h 0 (Nat.zero_le _)
  have le : x≤y := by
    have d : x<2^(x.log2+1) := Nat.lt_log2_self
    have r := Nat.log2_self_le (Nat.ne_of_gt py)
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : x.log2+1≤y.log2)
    omega
  have a := ((band py eq l).mp (h i l)).1
  have b := ((band py eq u).mp (h j u)).2
  obtain ⟨s,r,e⟩ := Nat.mod_eq_mod_iff.mp eq
  have g : r≤s := by
    apply Nat.le_of_not_gt; intro w
    have := Nat.mul_lt_mul_of_pos_right w (Nat.two_pow_pos t)
    omega
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_mul,Nat.mul_comm q] at e
  have form : y=x+2^t*q := by omega
  rw [form,add_center _ _ _ _ l] at a
  rw [form,add_center _ _ _ _ u] at b
  have m := Nat.mul_le_mul_right (2^K) bad
  rw [Nat.succ_mul] at m
  omega

theorem construct (px : 0<x) (fit : Fits x t)
    (large : ∀ i≤t, center x t i+2^t*3^t < 2^K) :
    ∃ y>0, Shift x y t K := by
  obtain ⟨m,l,h⟩ := peak (edge x t) t
  let W := 2^t*3^t
  have p : 0<W := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  let j := edge x t m*2^K/W+1
  refine ⟨x+2^t*j,Nat.lt_of_lt_of_le px (Nat.le_add_right ..),fun i u => ?_⟩
  have eq : x%2^t=(x+2^t*j)%2^t := (Nat.add_mul_mod_self_left ..).symm
  apply (band (Nat.lt_of_lt_of_le px (Nat.le_add_right ..)) eq u).mpr
  rw [add_center _ _ _ _ u]
  have low : edge x t m*2^K < W*j := Nat.lt_mul_div_succ _ p
  have high : W*j ≤ edge x t m*2^K+W := by
    unfold j; rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have f := Nat.mul_le_mul_right (2^K) (fit m l i u)
  rw [Nat.succ_mul] at f
  have := Nat.mul_le_mul_right (2^K) (h i u)
  have := large i u
  unfold W at *
  omega

theorem liftable_iff (px : 0<x) : Liftable x t ↔ Fits x t := by
  constructor
  · intro h i l j u
    obtain ⟨K,b,y,p,s⟩ := h (center x t i+1)
    rcases Nat.lt_trichotomy (edge x t i) (2*edge x t j) with a|a|a
    · exact a
    · exact False.elim (boundary_ne px l u a)
    have := limit_shift px p (by omega) s l u a
    have m : K<2^K := Nat.lt_two_pow_self
    omega
  intro f B
  obtain ⟨m,_,h⟩ := peak (center x t) t
  let K := B+center x t m+2^t*3^t
  refine ⟨K,by unfold K; omega,construct px f (fun i l => ?_)⟩
  have := h i l
  exact Nat.lt_of_le_of_lt (by unfold K; omega) Nat.lt_two_pow_self

theorem envelope (l : i≤t) :
    x*3^t ≤ center x t i ∧ center x t i ≤ x*3^t + 2^t*3^t := by
  obtain ⟨a,b⟩ := Maximal.affine_error x i
  have v := Nat.add_sub_of_le (Nat.le_trans (odds_le x i) l)
  have f := Nat.mul_le_mul_right (3^(t-odds x i)) a
  have g := Nat.mul_le_mul_right (3^(t-odds x i)) b
  rw [Nat.mul_comm (3^odds x i),Nat.mul_assoc,← Nat.pow_add,v] at f
  rw [Nat.add_mul,Nat.mul_comm (3^odds x i),Nat.mul_assoc x,Nat.mul_assoc (2^i) (3^_),
      ← Nat.pow_add,v] at g
  exact ⟨f,Nat.le_trans g (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)) _)⟩

theorem edge_dvd (px : 0<x) (t i : Nat) : 2^x.log2 ∣ edge x t i := by
  have h := Factors.backward x i
  have v := Nat.log2_self_le (Nat.ne_of_gt px)
  have w : 2^x.log2 < 2^(clock x i+1) := by
    unfold clock
    rw [Nat.add_assoc,Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.le_trans v h)
      (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos i))
  have g : x.log2 ≤ clock x i := Nat.le_of_not_gt (fun z =>
    Nat.not_le_of_lt w (Nat.pow_le_pow_right (by decide) z))
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 g) _

theorem large_lift (px : 0<x) (large : 2^t*3^t ≤ 2^x.log2) : Liftable x t := by
  apply (liftable_iff px).mpr
  intro i l j u
  rcases Nat.lt_trichotomy (edge x t i) (2*edge x t j) with a|a|a
  · exact a
  · exact False.elim (boundary_ne px l u a)
  have f (k : Nat) (h : k≤t) : edge x t k≤center x t k ∧ center x t k<2*edge x t k := by
    simpa using (band (K:=0) px (rfl : x%2^t=x%2^t) h).mp rfl
  have d := Nat.le_of_dvd (Nat.sub_pos_of_lt a)
    (Nat.dvd_sub (edge_dvd px t i) (Nat.dvd_mul_left_of_dvd (edge_dvd px t j) 2))
  have := (envelope (x:=x) l).2
  have := (envelope (x:=x) u).1
  have := (f i l).1
  have := (f j u).2
  omega

theorem return_obstruction (px : 0<x) (pt : 0<t) (cyc : run x t=x) :
    ∃ k, ¬ Liftable x k := by
  let a := odds x t
  let r := 3^a
  have p := Nat.pow_pos (by decide : 0<3) (n:=a)
  have m := amplify r (2^t) r (cycle_ratio x t px pt cyc)
  rw [← Nat.two_mul,Nat.mul_right_comm] at m
  have u : 2*(3^a)^r ≤ (2^t)^r := Nat.le_of_mul_le_mul_right
    (by rw [Nat.mul_comm ((2^t)^r)]; exact m) p
  refine ⟨t*r,fun h => ?_⟩
  have e := (liftable_iff px).mp h (t*r) (Nat.le_refl _) 0 (Nat.zero_le _)
  unfold edge clock at e
  rw [run_cycle _ _ _ cyc,cycle_odds _ _ _ cyc,show run x 0=x by rfl,show odds x 0=0 by rfl,
    Nat.zero_add,Nat.sub_zero,Nat.pow_add] at e
  have l := Nat.mul_le_mul_right r (odds_le x t)
  rw [← Nat.pow_mul,← Nat.pow_mul] at u
  have g := Nat.mul_le_mul_right (3^(t*r-a*r)) u
  rw [Nat.mul_assoc 2,← Nat.pow_add,Nat.add_sub_of_le l] at g
  rw [Nat.mul_right_comm,Nat.mul_left_comm 2] at e
  rw [Nat.mul_comm (2^x.log2)] at e
  exact Nat.not_le_of_lt e (Nat.mul_le_mul_right _ g)

theorem eventually_liftable_iff (px : 0<x) :
    (∀ t, ∃ B, ∀ i≥B, Liftable (run x i) t) ↔ Escapes x := by
  constructor
  · intro h i j l e
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    rw [run_add] at e
    obtain ⟨k,bad⟩ := return_obstruction (run_pos x i px) (by omega : 0<d) e.symm
    obtain ⟨B,hB⟩ := h k
    have := Nat.le_mul_of_pos_left B (show 0<d by omega)
    have g := hB (i+d*B) (by omega)
    rw [run_add,run_cycle _ _ _ e.symm] at g
    exact bad g
  intro esc t
  obtain ⟨B,h⟩ := esc.eventually (2*(2^t*3^t))
  refine ⟨B,fun i l => large_lift (run_pos x i px) ?_⟩
  have u := h i l
  have v := Nat.lt_log2_self (n:=run x i)
  rw [Nat.pow_succ] at v
  omega

end Collatz.Observation
