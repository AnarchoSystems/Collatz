import Collatz.Excursion

namespace Collatz.Range.Level

variable {b x y i j s : Nat}

def BandAt (b x i : Nat) := b*3^i≤x ∧ x<b*3^(i+1)

theorem exists_band (p : 0<b) (l : b≤x) : ∃ i, BandAt b x i := by
  have aux (k : Nat) (u : x<b*3^(k+1)) : ∃ i, BandAt b x i := by
    induction k with
    | zero => exact ⟨0,by simpa using l,u⟩
    | succ k ih =>
      by_cases v : x<b*3^(k+1)
      · exact ih v
      exact ⟨k+1,by omega,u⟩
  apply aux x
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ x))
    (Nat.le_trans (Nat.pow_le_pow_left (by decide) _) (Nat.le_mul_of_pos_left _ p)))

noncomputable def lvl (b x : Nat) :=
  if h : 0<b ∧ b≤x then Classical.choose (exists_band h.1 h.2) else 0

theorem at_level (p : 0<b) (l : b≤x) : BandAt b x (lvl b x) := by
  unfold lvl
  split
  · exact Classical.choose_spec (exists_band p l)
  omega

theorem BandAt.unique (a : BandAt b x i) (c : BandAt b x j) : i=j := by
  have h {u v : Nat} (f : BandAt b x u) (g : BandAt b x v) (d : u<v) : False :=
    Nat.not_le_of_lt f.2 (Nat.le_trans (Nat.mul_le_mul_left b
      (Nat.pow_le_pow_right (by decide) d)) g.1)
  exact Nat.le_antisymm (Nat.le_of_not_gt (h c a)) (Nat.le_of_not_gt (h a c))

theorem BandAt.box (a : BandAt b x i) : b*3^i≤x ∧ x<3*(b*3^i) := by
  unfold BandAt at a
  rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 3] at a
  exact a

noncomputable def changeBit (b x : Nat) :=
  if lvl b x=lvl b (step x) then 0 else 1

theorem shift (p : 0<b) (l : b≤x) (w : b≤step x) :
    (changeBit b x=0 ∧ lvl b (step x)=lvl b x ∧
      (x%2=0 ↔ 2*(b*3^lvl b x)≤x)) ∨
    (changeBit b x=1 ∧ ((x%2=0 ∧ lvl b (step x)+1=lvl b x ∧ x<2*(b*3^lvl b x)) ∨
      (x%2=1 ∧ lvl b (step x)=lvl b x+1 ∧ 2*(b*3^lvl b x)≤x))) := by
  have a := at_level p l
  have d := at_level p w
  have z := a.box
  unfold changeBit
  split
  · rename_i e
    rw [← e] at d
    have := d.box
    rcases Nat.mod_two_eq_zero_or_one x with k|k
    · have := even k; omega
    have := odd k; omega
  rename_i e
  have neg : ¬BandAt b (step x) (lvl b x) := fun h => e (h.unique d)
  unfold BandAt at neg
  rw [Nat.pow_succ,← Nat.mul_assoc] at neg
  rcases Nat.mod_two_eq_zero_or_one x with k|k
  · have := even k
    have ne : lvl b x≠0 := by
      intro r
      rw [r,Nat.pow_zero] at neg z
      omega
    obtain ⟨u,eu⟩ := Nat.exists_eq_succ_of_ne_zero ne
    rw [eu,Nat.pow_succ,← Nat.mul_assoc b] at neg z ⊢
    have q : BandAt b (step x) u := by
      unfold BandAt; rw [Nat.pow_succ,← Nat.mul_assoc]; omega
    have := d.unique q
    omega
  have := odd k
  have q : BandAt b (step x) (lvl b x+1) := by
    unfold BandAt; rw [Nat.pow_succ,← Nat.mul_assoc b,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc b,← Nat.mul_assoc]; omega
  have := d.unique q
  omega


theorem separated (p : 0<s) (l : s<65) (u v : Nat) :
    20145*(2^s*3^v)<19889*3^u ∨ 20145000*3^u<19869111*(2^s*3^v) := by
  by_cases a : u≤v
  · have g := Nat.pow_le_pow_right (by decide : 0<3) a
    have d := Nat.mul_le_mul_right (3^v) (Nat.pow_le_pow_right (by decide : 0<2) p)
    have := Nat.pow_pos (by decide : 0<3) (n:=u)
    right; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : v≤u)
  have f : 20145*2^s<19889*3^k ∨ 20145000*3^k<19869111*2^s := by
    by_cases h : k<65
    · exact gaps ⟨s,l⟩ ⟨k,h⟩ p
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : s≤64)
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 65≤k)
    left; omega
  rw [Nat.add_comm v k,Nat.pow_add,← Nat.mul_assoc 20145,← Nat.mul_assoc 19889,
    ← Nat.mul_assoc 20145000,← Nat.mul_assoc 19869111]
  exact f.imp (fun g => Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (by decide)))
    (fun g => Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (by decide)))

def Edge (b x : Nat) := Hot (b*3^lvl b x) x

theorem once (large : 65536≤b) (floor : ∀ i, b≤run x i) (v : Edge b x)
    (p : 0<s) (l : s<65) : ¬Edge b (run x s) := by
  intro u
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x s
  have a := Family.affine_trace (b:=1) rfl w tr
  have z := Capacity.charge (m:=b) rfl w tr (by
    intro i _; rw [NearBudget.one]; exact floor i)
  rw [len,wt,Nat.one_mul] at a
  rw [len,wt] at z
  have o := odds_le x s
  have := Nat.mul_le_mul_right (2^s*run x s) (by omega : odds x s ≤ 64)
  have := Nat.mul_le_mul_right (Family.correction w) (show 64000≤3*b by omega)
  have e : 999*(2^s*run x s) ≤ 1000*(3^odds x s*x) := by omega
  have r := Nat.mul_le_mul_left (3^odds x s) v.1
  have t := Nat.mul_le_mul_left (2^s) u.2
  have g := Nat.mul_le_mul_left (3^odds x s) v.2
  have k := Nat.mul_le_mul_left (2^s) u.1
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3^_) 10000] at r
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^_) 20145] at t
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3^_) 20145] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^_) 10000] at k
  rcases separated p l (odds x s+lvl b x) (lvl b (run x s)) with h|h
  · have d := Nat.mul_lt_mul_of_pos_right h (by omega : 0<b)
    rw [Nat.pow_add,Nat.mul_assoc 20145,Nat.mul_assoc 19889,Nat.mul_assoc (2^_),
        Nat.mul_assoc (3^_),Nat.mul_comm (3^lvl b x) b,Nat.mul_comm (3^lvl b (run x s)) b] at d
    omega
  have d := Nat.mul_lt_mul_of_pos_right h (by omega : 0<b)
  rw [Nat.pow_add,Nat.mul_assoc 20145000,Nat.mul_assoc 19869111,Nat.mul_assoc (2^_),
      Nat.mul_assoc (3^_),Nat.mul_comm (3^lvl b x) b,Nat.mul_comm (3^lvl b (run x s)) b] at d
  omega

variable {m : Nat}
open Classical in
noncomputable def mark (m x : Nat) : Nat :=
  if ∃ i<65, Edge m (run x i) ∧ run x i%2=1 then 1 else 0

theorem read (large : 65536≤m) (floor : ∀ i, m≤run x i)
    {i : Nat} (l : i<65) (u : Edge m (run x i)) : mark m x=run x i%2 := by
  have unique {a b : Nat} (lb : b<65) (v : Edge m (run x a)) (w : Edge m (run x b))
      (ab : a<b) : False := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ab)
    rw [run_add] at w
    exact once large (fun i => by rw [← run_add]; exact floor _) v (by omega) (by omega) w
  unfold mark
  split
  · rename_i e
    obtain ⟨j,k,v,p⟩ := e
    rcases Nat.lt_trichotomy i j with b|b|b
    · exact False.elim (unique k u v b)
    · rwa [b,eq_comm]
    exact False.elim (unique l v u b)
  rename_i e
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun b =>
    e ⟨i,l,u,by omega⟩)) |>.symm

theorem decode_block (large : 65536≤b)
    (h : ∀ i, b≤run x i) (g : ∀ i, b≤run y i) (r : Near x y)
    (same : lvl b x=lvl b y) (e : mark b x=mark b y)
    (c : ∀ i<65, lvl b (run x i)=lvl b (run y i) → changeBit b (run x i)=changeBit b (run y i)) :
    Factors.block x 65=Factors.block y 65 ∧ lvl b (run x 65)=lvl b (run y 65) := by
  suffices ∀ k≤65, Factors.block x k=Factors.block y k ∧ lvl b (run x k)=lvl b (run y k)
    from this 65 (Nat.le_refl _)
  intro k a
  induction k with
  | zero => exact ⟨rfl,same⟩
  | succ k ih =>
    obtain ⟨f,w⟩ := ih (by omega)
    have l : k<65 := a
    have d := c k l w
    have u := shift (by omega : 0<b) (h k) (by have u := h (k+1); rw [run_add] at u; exact u)
    have v := shift (by omega : 0<b) (g k) (by have u := g (k+1); rw [run_add] at u; exact u)
    rw [w] at u
    have z := r.follow f
    unfold Near at z
    have par : run x k%2=run y k%2 := by
      by_cases eq : run x k%2=run y k%2
      · exact eq
      have hot : Edge b (run x k) ∧ Edge b (run y k) := by
        unfold Edge Hot
        rw [w]
        omega
      rw [read large h l hot.1,read large g l hot.2] at e
      exact e
    refine ⟨join (b:=1) f (by simp [Factors.block,par]),?_⟩
    rw [run_add,run_add]
    change lvl b (step (run x k))=lvl b (step (run y k))
    omega

end Collatz.Range.Level
