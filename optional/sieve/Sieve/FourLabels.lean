import Collatz.Frequency

namespace Collatz.Range.FourLabels

variable {m x y i j s a t q : Nat}

def Allowed (s a : Nat) :=
  (s = 8 ∧ a = 5) ∨ (s = 19 ∧ a = 12) ∨ (s = 27 ∧ a = 17) ∨
  (s = 38 ∧ a = 24) ∨ (s = 46 ∧ a = 29) ∨ (s = 57 ∧ a = 36)

private def guess (s : Nat) := (41*s+3)/65

private theorem grid : ∀ i : Fin 65,
    1068*3^(guess i.val) < 3000*2^i.val ∧
    1067*2^i.val < 1000*3^(guess i.val+1) ∧
    (0 < i.val → 1000*3^(guess i.val) ≤ 1067*2^i.val →
      1000*2^i.val ≤ 1068*3^(guess i.val) → Allowed i.val (guess i.val)) := by
  unfold Allowed
  decide

theorem return_table (p : 0 < s) (l : s < 65)
    (u : 1000*3^a ≤ 1067*2^s) (v : 1000*2^s ≤ 1068*3^a) : Allowed s a := by
  obtain ⟨b,c,d⟩ := grid ⟨s,l⟩
  have b : 1068*3^(guess s) < 3000*2^s := b
  have c : 1067*2^s < 1000*3^(guess s+1) := c
  rcases Nat.lt_trichotomy a (guess s) with e | e | e
  · have w := Nat.pow_le_pow_right (by decide : 0 < 3) (show a+1 ≤ guess s by omega)
    rw [Nat.pow_succ] at w
    omega
  · rw [e] at u v
    rw [e]
    exact d p u v
  have w := Nat.pow_le_pow_right (by decide : 0 < 3) (show guess s+1 ≤ a by omega)
  omega

def Hot (m x : Nat) := 20000*m ≤ 10001*x ∧ 150000*x ≤ 320032*m

def Inside (m x t : Nat) :=
  ∀ i, i ≤ t → m ≤ run x i ∧ 5*run x i ≤ 16*m

theorem returns (large : 65536 ≤ m) (h : Inside m x s)
    (p : 0 < s) (l : s < 65) (u : Hot m x) (v : Hot m (run x s)) :
    Allowed s (odds x s) := by
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x s
  have g := Family.affine_trace (b:=1) rfl w tr
  have b := Capacity.charge (m:=m) rfl w tr (by
    intro i hi
    rw [NearBudget.one]
    exact (h i (by omega)).1)
  rw [len,wt,Nat.one_mul] at g
  rw [len,wt] at b
  have o := odds_le x s
  have z := Nat.mul_le_mul_right (2^s*run x s) (show odds x s ≤ 64 by omega)
  have f := Nat.mul_le_mul_right (Family.correction w) (show 192000 ≤ 3*m by omega)
  have px := Nat.mul_le_mul_left (3^odds x s) u.1
  have qx := Nat.mul_le_mul_left (3^odds x s) u.2
  have py := Nat.mul_le_mul_left (2^s) v.1
  have qy := Nat.mul_le_mul_left (2^s) v.2
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 10001] at px py
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 320032] at qx qy
  apply return_table p l
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc 1067]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  rw [Nat.mul_assoc,Nat.mul_assoc 1068]
  omega


def tag (x i : Nat) := (i - odds x i)%4

theorem distinct (large : 65536 ≤ m) (h : Inside m x 65) (ij : i < j)
    (l : j < 65) (u : Hot m (run x i)) (v : Hot m (run x j)) :
    tag x i ≠ tag x j := by
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt ij)
  rw [e,run_add] at v
  have g : Inside m (run x i) s := by
    intro k b
    rw [← run_add]
    exact h _ (by omega)
  have f := returns large g (by omega) (by omega) u v
  unfold Allowed at f
  unfold tag
  rw [e,odds_add]
  have z := odds_le x i
  omega

private theorem bit (m x k : Nat) (large : 65536 ≤ m) :
    ∃ b, b < 2 ∧ (Inside m x 65 →
      ∀ i, i < 65 → Hot m (run x i) → tag x i = k → b = run x i%2) := by
  by_cases z : ∃ j, j < 65 ∧ Hot m (run x j) ∧ tag x j = k
  · obtain ⟨j,l,v,e⟩ := z
    refine ⟨run x j%2, Nat.mod_lt _ (by decide), ?_⟩
    intro h i a u d
    rcases Nat.lt_trichotomy i j with r | r | r
    · exact False.elim (distinct large h r l u v (by rw [e,d]))
    · rw [r]
    exact False.elim (distinct large h r a v u (by rw [e,d]))
  refine ⟨0,by decide,?_⟩
  intro _ i a u d
  exact False.elim (z ⟨i,a,u,d⟩)

def Close (x y : Nat) := 10000*x ≤ 10001*y ∧ 10000*y ≤ 10001*x

private theorem follow (r : Close x y) (e : Factors.block x t = Factors.block y t) :
    Close (run x t) (run y t) ∧ odds x t = odds y t := by
  induction t generalizing x y with
  | zero => exact ⟨r,rfl⟩
  | succ t ih =>
    simp only [Factors.block,List.cons.injEq] at e
    have d : Close (step x) (step y) := by
      unfold Close at r
      unfold Close
      rcases Nat.mod_two_eq_zero_or_one x with a | a
      · have u := even a
        have v := even (show y%2 = 0 by omega)
        omega
      have u := odd a
      have v := odd (show y%2 = 1 by omega)
      omega
    obtain ⟨a,b⟩ := ih d e.2
    exact ⟨a,by rw [odds,odds,b,e.1]⟩

private theorem ambiguity (h : Inside m x 65) (g : Inside m y 65)
    (l : i < 65) (r : Close (run x i) (run y i))
    (d : run x i%2 ≠ run y i%2) : Hot m (run x i) ∧ Hot m (run y i) := by
  have a := h (i+1) l
  have b := g (i+1) l
  rw [run_add] at a b
  simp only [run] at a b
  unfold Close at r
  unfold Hot
  rcases Nat.mod_two_eq_zero_or_one (run x i) with u | u
  · have c := even u
    have f := odd (show run y i%2 = 1 by omega)
    omega
  have c := odd u
  have f := even (show run y i%2 = 0 by omega)
  omega


private theorem four (large : 65536 ≤ m) :
    ∃ f : Nat → Nat, (∀ x, f x < 16) ∧
      ∀ x y, Inside m x 65 → Inside m y 65 → Close x y → f x = f y →
        Factors.block x 65 = Factors.block y 65 := by
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun x =>
    Classical.axiomOfChoice (fun k => bit m x k large))
  let f := fun x => b x 0 + 2*b x 1 + 4*b x 2 + 8*b x 3
  have limits (x : Nat) : b x 0 < 2 ∧ b x 1 < 2 ∧ b x 2 < 2 ∧ b x 3 < 2 :=
    ⟨(hb x 0).1,(hb x 1).1,(hb x 2).1,(hb x 3).1⟩
  refine ⟨f,?_,?_⟩
  · intro x
    have := limits x
    unfold f
    omega
  intro x y h g r e
  have same (k : Nat) (l : k < 4) : b x k = b y k := by
    have u := limits x
    have v := limits y
    unfold f at e
    have a : b x 0 = b y 0 := by omega
    have c : b x 1 = b y 1 := by omega
    have d : b x 2 = b y 2 := by omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with z | z | z | z
    · rw [z,a]
    · rw [z,c]
    · rw [z,d]
    rw [z]
    omega
  apply Classical.byContradiction
  intro neq
  obtain ⟨i,l,p,d⟩ := mismatch neq
  obtain ⟨w,z⟩ := follow r p
  obtain ⟨u,v⟩ := ambiguity h g l w d
  have a := same (tag x i) (Nat.mod_lt _ (by decide))
  rw [(hb x _).2 h i l u rfl,(hb y _).2 g i l v (by unfold tag; rw [z])] at a
  exact d a

theorem histories (large : 65536 ≤ m) (q : Nat) :
    ∃ f : Nat → Nat, (∀ x, f x < 16^q) ∧
      ∀ x y, Inside m x (65*q) → Inside m y (65*q) → Close x y → f x = f y →
        Factors.block x (65*q) = Factors.block y (65*q) := by
  induction q with
  | zero =>
    refine ⟨fun _ => 0,fun _ => Nat.zero_lt_one,?_⟩
    intro x y _ _ _ _
    rfl
  | succ q ih =>
    obtain ⟨f,hf,df⟩ := four large
    obtain ⟨g,hg,dg⟩ := ih
    refine ⟨fun x => f x + 16*g (run x 65),?_,?_⟩
    · intro x
      have a := hf x
      have b := hg (run x 65)
      rw [Nat.pow_succ]
      simp only
      omega
    rw [Nat.mul_succ,Nat.add_comm]
    have cut (x : Nat) (h : Inside m x (65+65*q)) :
        Inside m x 65 ∧ Inside m (run x 65) (65*q) := by
      refine ⟨fun i l => h i (by omega),?_⟩
      intro i l
      rw [← run_add]
      exact h _ (by omega)
    intro x y h k r e
    have a := hf x
    have b := hf y
    simp only at e
    have d := df x y (cut x h).1 (cut y k).1 r (by omega)
    exact join d (dg _ _ (cut x h).2 (cut y k).2 (follow r d).1 (by omega))

private def bin (m x : Nat) := (10000*x)/m - 10000

private theorem bounds (large : 65536 ≤ m) (h : Inside m x t) :
    bin m x < 22001 ∧ 10000 ≤ (10000*x)/m := by
  have u : m ≤ x ∧ 5*x ≤ 16*m := h 0 (Nat.zero_le _)
  have p : 0 < m := by omega
  have a : 10000 ≤ (10000*x)/m := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have b : (10000*x)/m < 32001 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  unfold bin
  omega

private theorem near_bin (large : 65536 ≤ m) (h : Inside m x t) (g : Inside m y t)
    (e : bin m x = bin m y) : 10000*x ≤ 10001*y ∧ x < y+m := by
  have u := (bounds large h).2
  have v := (bounds large g).2
  unfold bin at e
  have z : (10000*x)/m = (10000*y)/m := by omega
  have a := Nat.mod_add_div (10000*x) m
  rw [z] at a
  have b := Nat.mod_add_div (10000*y) m
  have c := Nat.mod_lt (10000*x) (show 0 < m by omega)
  have w : m ≤ y := (g 0 (Nat.zero_le _)).1
  omega


/-- The starts can lie on different trajectories. Only a finite stay
through time 65*q is needed. -/
theorem population (large : 65536 ≤ m) (width : m ≤ 2^(65*q))
    (xs : Nat → Nat) (live : ∀ i, i < t → Inside m (xs i) (65*q))
    (diff : ∀ i j, i < j → j < t → xs i ≠ xs j) :
    t ≤ 22001*16^q := by
  obtain ⟨f,hf,decode⟩ := histories large q
  let code := fun i => bin m (xs i) + 22001*f (xs i)
  have p := Nat.pow_pos (n:=q) (by decide : 0 < 16)
  apply Nat.le_of_not_gt
  intro crowded
  obtain ⟨i,j,a,b,e⟩ := pigeon (22001*16^q-1) code (by
    intro k l
    have u := (bounds large (live k (by omega))).1
    have v := hf (xs k)
    unfold code
    omega)
  have h := live i (by omega)
  have g := live j (by omega)
  have u := (bounds large h).1
  have v := (bounds large g).1
  unfold code at e
  have z : bin m (xs i) = bin m (xs j) := by omega
  obtain ⟨r,c⟩ := near_bin large h g z
  obtain ⟨w,d⟩ := near_bin large g h z.symm
  have same := decode _ _ h g ⟨r,w⟩ (by omega)
  have ne := diff i j a (by omega)
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have := Nat.le_of_dvd (by omega : 0 < xs j - xs i)
      (Factors.divides (Nat.le_of_lt l) same)
    omega
  have := Nat.le_of_dvd (by omega : 0 < xs i - xs j)
    (Factors.divides (Nat.le_of_lt l) same.symm)
  omega

theorem period (large : 65536 ≤ m) (width : m ≤ 2^(65*q))
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m) (fresh : Fresh x t) :
    t ≤ 22001*16^q := by
  apply population large width (run x) _ fresh
  intro i _ j _
  rw [← run_add]
  exact stay _

private theorem scale (l : 304 ≤ q) :
    (22001*16^(q+1))^16 ≤ 2^(65*q) := by
  have b := Nat.mul_le_mul_right (16^(q+1)) (by decide : 22001 ≤ 2^15)
  apply Nat.le_trans (Nat.pow_le_pow_left b 16)
  rw [show (16:Nat) = 2^4 by decide,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sparse (large : 65536 ≤ m) (huge : 2^(65*304) < m)
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m) (fresh : Fresh x t) :
    t^16 < m := by
  have aux (k : Nat) (h : m ≤ 2^(65*k)) : t^16 < m := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.pow_zero] at h; omega
    | succ k ih =>
      by_cases small : m ≤ 2^(65*k)
      · exact ih small
      have l : 304 ≤ k := by
        apply Nat.le_of_not_gt
        intro z
        have u := Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 65*(k+1) ≤ 65*304 by omega)
        exact Nat.not_lt_of_ge (Nat.le_trans h u) huge
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left
        (period large h stay fresh) 16) (scale l)) (Nat.lt_of_not_ge small)
  exact aux m (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cycle_exclusion (large : 65536 ≤ m) (huge : 2^(65*304) < m)
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m)
    (pt : 0 < t) (ret : run x t = x) (ext : LogBound) : False := by
  obtain ⟨k,p,e,f⟩ := primitive x t pt ret
  have floor := fun i => (stay i).1
  by_cases small : k ≤ 2000000
  · have a := finite_min large floor p e small
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 65 ≤ 65*304)
    exact Nat.not_lt_of_ge (Nat.le_trans a b) huge
  exact Nat.not_lt_of_ge (tall_min large floor e (by omega) ext) (sparse large huge stay f)


/-- The extra arithmetic input for lowering the threshold. This finite
statement about powers is kept separate from the asymptotic result. -/
def FiniteGap :=
  ∀ q t a d : Nat, q ≤ 304 → 0 < t → t ≤ 22001*16^q → a ≤ t →
    0 < d → 3^a+d = 2^t →
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d

theorem cycle_bound (large : 2^41 < m)
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m)
    (pt : 0 < t) (ret : run x t = x) (ext : LogBound) (finite : FiniteGap) : False := by
  have pm : 65536 ≤ m := by omega
  by_cases huge : 2^(65*304) < m
  · exact cycle_exclusion pm huge stay pt ret ext
  obtain ⟨k,p,e,f⟩ := primitive x t pt ret
  have px : 0 < x := Nat.lt_of_lt_of_le (by omega : 0 < m) (show m ≤ x from (stay 0).1)
  have g := cycle_ratio x k px p e
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
  have z := Factors.deficit px e (fun i => (stay i).1) w.symm
  have pd : 0 < d := by omega
  have aux (q : Nat) (l : q ≤ 304) (h : m ≤ 2^(65*q)) : False := by
    induction q with
    | zero => rw [Nat.mul_zero,Nat.pow_zero] at h; omega
    | succ q ih =>
      have b := finite (q+1) k _ d l p (period pm h stay f) (odds_le x k) pd w.symm
      have u := Nat.le_of_mul_le_mul_right (Nat.le_trans z b) pd
      rw [Nat.add_sub_cancel] at u
      exact ih (by omega) (by omega)
  exact aux 304 (Nat.le_refl _) (Nat.le_of_not_gt huge)

end Collatz.Range.FourLabels
