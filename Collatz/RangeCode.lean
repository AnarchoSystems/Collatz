import Collatz.Branch

/-! A shorter code block trades weaker compression for a wider cycle interval.
Adapted from Range.Strip in Branch.lean. -/

namespace Collatz.Range.Nineteen

variable {n m M x y t : Nat}

/-- A cycle with little room to choose the next branch. -/
structure Strip (n m M : Nat) : Prop extends Lap n m M where
  large : 65536 ≤ m
  thin : 25*M ≤ 78*m

def Hot (m x : Nat) := 19889*m ≤ 10000*x ∧ 10000*x ≤ 20916*m

set_option maxHeartbeats 6000000 in
theorem gaps : ∀ s a : Fin 19, 0<s.val →
    20916*2^s.val < 19889*3^a.val ∨ 20916000*3^a.val < 19869111*2^s.val := by
  decide +kernel

theorem local_floor_once (large : 65536≤m) (floor : ∀ i < t, m≤run x i) (v : Hot m x)
    (p : 0<t) (l : t<19) : ¬Hot m (run x t) := by
  intro u
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x t
  have a := Family.affine_trace (b:=1) rfl w tr
  have z := Capacity.charge (m:=m) rfl w tr (by
    intro i h; rw [NearBudget.one]; exact floor i (len ▸ h))
  rw [len,wt,Nat.one_mul] at a
  rw [len,wt] at z
  have o := odds_le x t
  have j := Nat.mul_le_mul_right (2^t*run x t) (by omega : odds x t ≤ 18)
  have f := Nat.mul_le_mul_right (Family.correction w) (show 18000≤3*m by
    omega)
  have e : 999*(2^t*run x t) ≤ 1000*(3^odds x t*x) := by omega
  have r := Nat.mul_le_mul_left (3^odds x t) v.1
  have s := Nat.mul_le_mul_left (2^t) u.2
  have g := Nat.mul_le_mul_left (3^odds x t) v.2
  have k := Nat.mul_le_mul_left (2^t) u.1
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3^_) 10000] at r
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^_) 20916] at s
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3^_) 20916] at g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (2^_) 10000] at k
  rcases gaps ⟨t,l⟩ ⟨odds x t,by omega⟩ p with b|b
  · have d := Nat.mul_lt_mul_of_pos_right b (by omega : 0<m)
    simp only [Nat.mul_assoc] at d
    omega
  have d := Nat.mul_lt_mul_of_pos_right b (by omega : 0<m)
  simp only [Nat.mul_assoc] at d
  omega


theorem floor_once (large : 65536≤m) (floor : ∀ i, m≤run x i) (v : Hot m x)
    (p : 0<t) (l : t<19) : ¬Hot m (run x t) :=
  local_floor_once large (fun i _ => floor i) v p l

theorem Strip.once (c : Strip n m M) (h : On n x) (v : Hot m x)
    (p : 0<t) (l : t<19) : ¬Hot m (run x t) :=
  floor_once c.large (fun i => (c.bounds (later h i)).1) v p l

theorem Strip.ambiguity (c : Strip n m M) (h : On n x) (g : On n y)
    (r : Near x y) (d : x%2≠y%2) : Hot m x ∧ Hot m y := by
  have := c.thin
  have := c.bounds (next h)
  have := c.bounds (next g)
  unfold Near at r
  unfold Hot
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have := even e
    have := odd (show y%2=1 by omega)
    omega
  have := odd e
  have := even (show y%2=0 by omega)
  omega

open Classical in
noncomputable def mark (m x : Nat) : Nat :=
  if ∃ i<19, Hot m (run x i) ∧ run x i%2=1 then 1 else 0

theorem local_floor_read (large : 65536≤m) (floor : ∀ i < 19, m≤run x i)
    {i : Nat} (l : i<19) (u : Hot m (run x i)) : mark m x=run x i%2 := by
  have unique {a b : Nat} (lb : b<19) (v : Hot m (run x a)) (w : Hot m (run x b))
      (ab : a<b) : False := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ab)
    rw [run_add] at w
    exact local_floor_once (t:=s) large (fun i h => by rw [← run_add]; exact floor _ (by omega))
      v (by omega) (by omega) w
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

theorem floor_read (large : 65536≤m) (floor : ∀ i, m≤run x i)
    {i : Nat} (l : i<19) (u : Hot m (run x i)) : mark m x=run x i%2 :=
  local_floor_read large (fun i _ => floor i) l u

theorem Strip.read (c : Strip n m M) (h : On n x)
    {i : Nat} (l : i<19) (u : Hot m (run x i)) : mark m x=run x i%2 :=
  floor_read c.large (fun j => (c.bounds (later h j)).1) l u

theorem Strip.decode (c : Strip n m M) (h : On n x) (g : On n y)
    (r : Near x y) (e : mark m x=mark m y) :
    Factors.block x 19=Factors.block y 19 := by
  apply Classical.byContradiction
  intro d
  obtain ⟨i,l,b,z⟩ := mismatch d
  obtain ⟨u,v⟩ := c.ambiguity (later h _) (later g _) (r.follow b) z
  rw [c.read h l u,c.read g l v] at e
  exact z e


noncomputable def bits (m x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => mark m x + 2*bits m (run x 19) q

theorem mark_lt (m x : Nat) : mark m x < 2 := by
  unfold mark; split <;> decide

theorem bits_lt (m x q : Nat) : bits m x q<2^q := by
  induction q generalizing x with
  | zero => simp [bits]
  | succ q ih =>
    rw [bits,Nat.pow_succ]
    have := ih (run x 19)
    have := mark_lt m x
    omega

theorem Strip.histories (c : Strip n m M) (h : On n x) (g : On n y)
    (r : Near x y) (q : Nat) (e : bits m x q=bits m y q) :
    Factors.block x (19*q)=Factors.block y (19*q) := by
  induction q generalizing x y with
  | zero => rfl
  | succ q ih =>
    rw [bits,bits] at e
    have := mark_lt m x
    have := mark_lt m y
    have d := c.decode h g r (by omega)
    rw [Nat.mul_succ,Nat.add_comm]
    exact join d (ih (later h _) (later g _) (r.follow d) (by omega))

theorem bin_bound (p : 0<m) (lo : m≤x) (hi : 25*x≤78*m) :
    weight m x / m < 242 := by
  apply (Nat.div_lt_iff_lt_mul p).mpr
  unfold weight; (repeat' split) <;> omega

theorem Strip.bin (c : Strip n m M) (h : On n x) : weight m x / m < 242 :=
  bin_bound c.pos (c.bounds h).1 (Nat.le_trans (Nat.mul_le_mul_left _ (c.bounds h).2) c.thin)

theorem nearby (u : m≤x) (v : m≤y) (p : 0<m)
    (e : weight m x / m=weight m y / m) : 180*x≤181*y ∧ 90*x<90*y+m := by
  have j := Nat.mod_add_div (weight m x) m
  rw [e] at j
  have k := Nat.mod_add_div (weight m y) m
  have z := Nat.mod_lt (weight m x) p
  have : weight m x < weight m y + m := by omega
  clear j k z e
  unfold weight at this
  (repeat' split at this) <;> omega

noncomputable def label (m x q : Nat) := weight m x / m + 242*bits m x q

theorem Strip.inject (c : Strip n m M) (h : On n x) (g : On n y)
    {q : Nat} (l : m≤2^(19*q+6)) (e : label m x q=label m y q) : x=y := by
  unfold label at e
  have k := congrArg (·%242) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (c.bin h),Nat.mod_eq_of_lt (c.bin g)] at k
  have u := Nat.eq_of_mul_eq_mul_left (by decide : 0<242) (Nat.add_left_cancel (k ▸ e : weight m y / m + 242*bits m x q = weight m y / m + 242*bits m y q))
  obtain ⟨a,b⟩ := nearby (c.bounds h).1 (c.bounds g).1 c.pos k
  obtain ⟨d,f⟩ := nearby (c.bounds g).1 (c.bounds h).1 c.pos k.symm
  rw [Nat.pow_add] at l
  have z := c.histories h g ⟨a,d⟩ q u
  rcases Nat.lt_trichotomy x y with s|s|s
  · have := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (Nat.le_of_lt s) z)
    omega
  · exact s
  have := Nat.le_of_dvd (by omega : 0<x-y) (Factors.divides (Nat.le_of_lt s) z.symm)
  omega

theorem Strip.period (c : Strip n m M) (fresh : Fresh n t)
    (q : Nat) (l : m≤2^(19*q+6)) : t≤242*2^q := by
  have p := Nat.two_pow_pos q
  apply Nat.le_of_not_gt
  intro b
  obtain ⟨i,j,a,d,e⟩ := pigeon (242*2^q-1) (fun i => label m (run n i) q) (by
    intro i _
    have := c.bin (x:=run n i) ⟨i,rfl⟩
    have := bits_lt m (run n i) q
    unfold label
    omega)
  exact fresh i j a (by omega) (c.inject ⟨i,rfl⟩ ⟨j,rfl⟩ l e)

end Collatz.Range.Nineteen
