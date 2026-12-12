import obstructions.ancestors.BranchTable
import Collatz.Progressions

namespace Collatz.Forest

variable {x y z a b p k B : Nat}

def Branch (y x a p : Nat) :=
  0 < a ∧ 0 < p ∧ p < 10000 ∧ 2^a*y = 3*x+1 ∧ x%3 ≠ 0 ∧
  (W y*p)^4 * (2^a)^3 ≤ (10000*W x)^4 * 27

theorem lift_check (h : check (y%729) a p) : ∃ x, Branch y x a p := by
  obtain ⟨ha,hp,lt,e,unit,c⟩ := h
  let r := y%729
  let z := (2^a*r-1)/3
  let t := 2^a*(y/729)
  have f : 2^a*y = 3*(z+243*t)+1 := by
    have d := congrArg (2^a * ·) (Nat.mod_add_div y 729)
    rw [Nat.left_distrib,Nat.mul_left_comm (2^a) 729,e] at d
    unfold z r t
    omega
  have v : W (z+243*t) = W z := by unfold W; rw [Nat.add_mul_mod_self_left]
  have w : W (y%729) = W y := by unfold W; rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)]
  refine ⟨_,ha,hp,lt,f,?_,?_⟩
  · have u : z%3 ≠ 0 := unit
    omega
  · rw [v,← w]; exact c

theorem branches (u : y%3 ≠ 0) :
    0 < W y ∧ W y ≤ 100000 ∧
    ∃ x z v w a b p q s u, a < b ∧ b < a+6 ∧ b ≤ 6 ∧ p+q+s+u = 10000 ∧
      Branch y x a p ∧ Branch y z b q ∧ Branch y v (a+6) s ∧ Branch y w (b+6) u := by
  have h := table ⟨y%729,by omega⟩ (by
    change y%729%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729)]
    exact u)
  obtain ⟨n,l,ab,ba,c,d,e,f⟩ := h
  obtain ⟨x,hx⟩ := lift_check (y := y) c
  obtain ⟨z,hz⟩ := lift_check (y := y) d
  obtain ⟨v,hv⟩ := lift_check (y := y) e
  obtain ⟨w,hw⟩ := lift_check (y := y) f
  have eq : W (y%729) = W y := by unfold W; rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729)]
  rw [← eq]
  refine ⟨n,l,x,z,v,w,_,_,_,_,_,_,ab,ba,?_,?_,hx,hz,hv,hw⟩
  · have bound : ∀ i : Fin 9, #[0,4,3,0,6,5,0,6,5][i.val]?.getD 0 ≤ (6:Nat) := by decide
    exact bound ⟨(y%729)%9,by omega⟩
  have := hw.2.1
  omega

theorem Branch.odd (h : Branch y x a p) : x%2 = 1 := by
  obtain ⟨l,_,_,e,_⟩ := h
  cases a with
  | zero => omega
  | succ a => rw [Nat.pow_succ,Nat.mul_right_comm] at e; omega

theorem Branch.path (h : Branch y x a p) :
    run x a = y ∧ ∀ i, 0 < i → i < a → run x i % 2 = 0 := by
  have s := Progressions.odd_step x h.odd
  obtain ⟨l,_,_,e,_⟩ := h
  cases a with
  | zero => omega
  | succ a =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have r : step x = 2^a*y := by omega
    constructor
    · rw [run,r]; exact (fall _ _).1
    intro i hi lt
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ a by omega)
      rw [run,r,f,Nat.add_right_comm,Nat.pow_succ,Nat.pow_add,
        Nat.mul_assoc,Nat.mul_assoc,(fall _ _).1,Nat.mul_left_comm (2^d)]
      omega

def Anc (x y : Nat) := ∃ i, run x i = y
def Aperiodic (y : Nat) := ∀ i, 0 < i → run y i ≠ y

theorem Anc.trans (h : Anc x y) (g : Anc y z) : Anc x z := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := g
  exact ⟨i+j,by rw [run_add,e,f]⟩

theorem Aperiodic.back (h : Aperiodic y) (r : Anc x y) : Aperiodic x := by
  obtain ⟨j,e⟩ := r
  intro i hi f
  apply h i hi
  rw [← e,← run_add,Nat.add_comm,run_add,f]

theorem Aperiodic.unique (h : Aperiodic y) {i j : Nat}
    (l : run x i = y) (r : run x j = y) : i = j := by
  have aux {a b : Nat} (e : run x a = y) (f : run x b = y) : b ≤ a := by
    apply Nat.le_of_not_gt
    intro lt
    apply h (b-a) (by omega)
    rw [← e,← run_add,Nat.add_sub_of_le (Nat.le_of_lt lt),f,e]
  have := aux l r
  have := aux r l
  omega

theorem Branch.excludes (h : Branch y x a p) (ap : Aperiodic y) (t : Anc z x) :
    z ≠ y := by
  rintro rfl
  obtain ⟨i,e⟩ := t
  exact ap (i+a) (Nat.add_pos_right _ h.1) (by rw [run_add,e,h.path.1])

theorem disjoint {w u v : Nat} (ap : Aperiodic y) (l : a < b)
    (h : Branch y x a u) (g : Branch y z b v) (r : Anc w x) (s : Anc w z) : False := by
  obtain ⟨i,e⟩ := r
  obtain ⟨j,f⟩ := s
  have eq := ap.unique (x := w) (i := i+a) (j := j+b)
    (by rw [run_add,e,h.path.1]) (by rw [run_add,f,g.path.1])
  have ha := h.1
  have even := g.path.2 (i-j) (by omega) (by omega)
  rw [← f,← run_add,Nat.add_sub_of_le (by omega : j ≤ i),e,h.odd] at even
  contradiction

-- The budget k at y allows at least k/3 distinct starting values bounded by B.
def Fits (y k B : Nat) := 100000^4 * k^4 * y^3 ≤ B^3 * (W y)^4

theorem allocation (h : Branch y x a p) (k : Nat) :
    (W y)^4 * (k*p/10000)^4 * x^3 ≤ k^4 * y^3 * (W x)^4 := by
  have estimate := h.2.2.2.2.2
  have e := h.2.2.2.1
  have r := Nat.pow_le_pow_left (show 3*x ≤ 2^a*y by omega) 3
  have s := Nat.pow_le_pow_left (Nat.div_mul_le_self (k*p) 10000) 4
  have t := Nat.mul_le_mul (Nat.mul_le_mul r s) estimate
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 27*10000^4*p^4*(2^a)^3 from
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos h.2.1)) (Nat.pow_pos (Nat.pow_pos (by decide))))
  simp only [Nat.mul_pow,show 3^3 = 27 by decide,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at t ⊢
  exact t

theorem Fits.child (fit : Fits y k B) (h : Branch y x a p) (wy : 0 < W y) :
    Fits x (k*p/10000) B := by
  unfold Fits at *
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos wy (n:=4))
  have s := Nat.mul_le_mul_left (100000^4) (allocation h k)
  have t := Nat.mul_le_mul_right ((W x)^4) fit
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at s t ⊢
  exact Nat.le_trans s t

theorem Fits.bound (fit : Fits y k B) (h : 0 < k) (w : W y ≤ 100000) : y ≤ B := by
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100000^4 by decide)
  have a := Nat.mul_le_mul_right (y^3) (Nat.le_mul_of_pos_right (100000^4)
    (Nat.pow_pos h (n:=4)))
  have b := Nat.mul_le_mul_left (B^3) (Nat.pow_le_pow_left w 4)
  rw [Nat.mul_comm (B^3) (100000^4)] at b
  exact Nat.le_trans a (Nat.le_trans fit b)

theorem split_lt (hk : 0 < k) (hp : p < 10000) : k*p/10000 < k :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000)).mpr (Nat.mul_lt_mul_of_pos_left hp hk)

def Nodes (xs : List Nat) (y B : Nat) :=
  xs.Nodup ∧ ∀ x ∈ xs, x%3 ≠ 0 ∧ x ≤ B ∧ Anc x y

-- The allocations lose at most three units to rounding. Counting the
-- parent pays for these losses at the rate of three units per node.
theorem many (k y B : Nat) (u : y%3 ≠ 0) (ap : Aperiodic y) (fit : Fits y k B) :
    ∃ xs : List Nat, k ≤ 3*xs.length ∧ Nodes xs y B := by
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases zero : k = 0
    · exact ⟨[],by simp [zero],by simp [Nodes]⟩
    obtain ⟨wy,w,x,z,v,t,a,b,p,q,s,r,ab,ba,_,sum,h,g,f,d⟩ := branches u
    have grow {m e j : Nat} (c : Branch y m e j) :=
      ih _ (split_lt (by omega : 0 < k) c.2.2.1) m c.2.2.2.2.1
        (ap.back ⟨_,c.path.1⟩) (fit.child c wy)
    obtain ⟨xs,lx,nx,sx⟩ := grow h
    obtain ⟨zs,lz,nz,sz⟩ := grow g
    obtain ⟨vs,lv,nv,sv⟩ := grow f
    obtain ⟨ts,lt,nt,st⟩ := grow d
    refine ⟨y :: (xs ++ (zs ++ (vs ++ ts))),?_,List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
    · have eq := congrArg (k * ·) sum
      simp only [Nat.left_distrib] at eq
      simp only [List.length_cons,List.length_append]
      omega
    · intro a
      simp only [List.mem_append] at a
      rcases a with a|a|a|a
      · exact h.excludes ap (sx _ a).2.2 rfl
      · exact g.excludes ap (sz _ a).2.2 rfl
      · exact f.excludes ap (sv _ a).2.2 rfl
      · exact d.excludes ap (st _ a).2.2 rfl
    · simp only [List.nodup_append,List.mem_append]
      refine ⟨nx,⟨nz,⟨nv,nt,?_⟩,?_⟩,?_⟩
      · rintro i hi j hj rfl
        exact disjoint ap (by omega) f d (sv _ hi).2.2 (st _ hj).2.2
      · rintro i hi j (hj|hj) rfl
        · exact disjoint ap ba g f (sz _ hi).2.2 (sv _ hj).2.2
        · exact disjoint ap (by omega) g d (sz _ hi).2.2 (st _ hj).2.2
      · rintro i hi j (hj|hj|hj) rfl
        · exact disjoint ap ab h g (sx _ hi).2.2 (sz _ hj).2.2
        · exact disjoint ap (by omega) h f (sx _ hi).2.2 (sv _ hj).2.2
        · exact disjoint ap (by omega) h d (sx _ hi).2.2 (st _ hj).2.2
    · intro i hi
      simp only [List.mem_cons,List.mem_append] at hi
      rcases hi with rfl|e|e|e|e
      · exact ⟨u,fit.bound (by omega) w,0,rfl⟩
      · obtain ⟨a,b,c⟩ := sx _ e
        exact ⟨a,b,c.trans ⟨_,h.path.1⟩⟩
      · obtain ⟨a,b,c⟩ := sz _ e
        exact ⟨a,b,c.trans ⟨_,g.path.1⟩⟩
      · obtain ⟨a,b,c⟩ := sv _ e
        exact ⟨a,b,c.trans ⟨_,f.path.1⟩⟩
      · obtain ⟨a,b,c⟩ := st _ e
        exact ⟨a,b,c.trans ⟨_,d.path.1⟩⟩

-- Two periodic odd predecessors would have the same predecessor history
-- on their common cycle. The longer path instead has an even interior.
theorem one_free {p q : Nat} (l : a < b) (h : Branch y x a p) (g : Branch y z b q) :
    Aperiodic x ∨ Aperiodic z := by
  by_cases u : Aperiodic x
  · exact .inl u
  obtain ⟨i,hi,e⟩ : ∃ i, 0<i ∧ run x i=x := by
    apply Classical.byContradiction
    exact fun no => u fun i p w => no ⟨i,p,w⟩
  right
  intro j hj f
  let L := i*j*a
  have ha := h.1
  have la : a ≤ L := Nat.le_mul_of_pos_left _ (Nat.mul_pos hi hj)
  have ex : run x L=x := by unfold L; rw [Nat.mul_assoc]; exact run_cycle _ _ _ e
  have ez : run z L=z := by unfold L; rw [Nat.mul_comm i,Nat.mul_assoc]; exact run_cycle _ _ _ f
  have w : run (run z (b-a)) a = run x a := by
    rw [← run_add,Nat.sub_add_cancel (by omega),g.path.1,h.path.1]
  have r := congrArg (fun m => run m (L-a)) w
  rw [← run_add (run z _),← run_add x,Nat.add_sub_of_le la,ex,
    ← run_add z,Nat.add_comm,run_add,ez] at r
  have v := g.path.2 (b-a) (by omega) (by omega)
  rw [r,h.odd] at v
  contradiction

theorem bounded_root (m : Nat) (hm : m%3 ≠ 0) :
    ∃ y, y%3 ≠ 0 ∧ Aperiodic y ∧ Anc y m ∧ 3*y < 64*m := by
  obtain ⟨_,_,x,z,v,w,a,b,p,q,s,r,ab,_,le,_,h,g,_,_⟩ := branches hm
  have bound {y i j : Nat} (u : Branch m y i j) (l : i≤6) : 3*y < 64*m := by
    have := Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) l)
    have := u.2.2.2.1
    omega
  rcases one_free ab h g with u|u
  · exact ⟨x,h.2.2.2.2.1,u,⟨a,h.path.1⟩,bound h (by omega)⟩
  · exact ⟨z,g.2.2.2.2.1,u,⟨b,g.path.1⟩,bound g le⟩

theorem root (m : Nat) (hm : m%3 ≠ 0) : ∃ y, y%3 ≠ 0 ∧ Aperiodic y ∧ Anc y m := by
  obtain ⟨y,u,a,r,_⟩ := bounded_root m hm
  exact ⟨y,u,a,r⟩

theorem cube_at (y : Nat) (u : y%3 ≠ 0) (a : Aperiodic y) (s : Nat) :
    ∃ xs : List Nat, s^3 ≤ xs.length ∧ Nodes xs y (300000^2*y*s^4) := by
  have fit : Fits y (3*s^3) (300000^2*y*s^4) := by
    have wy := (branches u).1
    unfold Fits
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos wy))
    rw [Nat.mul_pow 3,Nat.mul_pow _ (s^4),Nat.mul_pow _ y,
      ← Nat.pow_mul s 3 4,← Nat.pow_mul s 4 3,Nat.mul_comm 4 3,
      Nat.mul_right_comm ((300000^2)^3),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨xs,l,d,f⟩ := many _ _ _ u a fit
  exact ⟨xs,by omega,d,f⟩

theorem cube_count (m : Nat) (hm : m%3 ≠ 0) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat,
      s^3 ≤ xs.length ∧ Nodes xs m (C*s^4) := by
  obtain ⟨y,u,a,r⟩ := root m hm
  refine ⟨300000^2*y,Nat.mul_pos (by decide) (by omega),fun s => ?_⟩
  obtain ⟨xs,l,d,f⟩ := cube_at y u a s
  refine ⟨xs,by omega,d,fun x hx => ?_⟩
  obtain ⟨p,b,c⟩ := f x hx
  exact ⟨p,b,c.trans r⟩

def exceptions (N : Nat) (xs : List Nat) :=
  xs.Nodup ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ N ∧ ¬ ReachesOne x

theorem exceptions_if_false (bad : ¬ Conjecture) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat,
      s^3 ≤ xs.length ∧ exceptions (C*s^4) xs := by
  have witness : ∃ n, 0 < n ∧ ¬ ReachesOne n := by
    apply Classical.byContradiction
    intro no
    exact bad (fun n p => Classical.byContradiction (fun h => no ⟨n,p,h⟩))
  obtain ⟨n,p,h⟩ := witness
  obtain ⟨i,u⟩ := reaches_unit n p
  obtain ⟨C,c,r⟩ := cube_count _ u
  refine ⟨C,c,fun s => ?_⟩
  obtain ⟨xs,l,d,f⟩ := r s
  refine ⟨xs,l,d,fun x hx => ?_⟩
  obtain ⟨a,b,t,e⟩ := f _ hx
  exact ⟨by omega,b,fun win => h (rewind n i (e ▸ Progressions.forward x t win))⟩

theorem input_bound (n t : Nat) : n ≤ 2^t * run n t := by
  induction t generalizing n with
  | zero => simp [run]
  | succ t ih =>
    rw [run,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    have l : n ≤ 2*step n := by unfold step; split <;> omega
    exact Nat.le_trans l (Nat.mul_le_mul_left 2 (ih _))

def images (xs : List Nat) (T : Nat) :=
  xs.flatMap fun x => (List.range (T+1)).map (run x)

theorem images_length (xs : List Nat) (T : Nat) :
    (images xs T).length = (T+1)*xs.length := by
  induction xs with
  | nil => simp [images]
  | cons x xs ih =>
    unfold images at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

/-- At least s³ distinct positive members up to C*s⁴ of any arithmetic
    progression reach any fixed target not divisible by three. -/
theorem progression_count (r d m : Nat) (hd : 0 < d) (hm : m%3 ≠ 0) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat, s^3 ≤ xs.length ∧ xs.Nodup ∧
      ∀ x ∈ xs, 0 < x ∧ x ≤ C*s^4 ∧ (∃ j, x = r+d*j) ∧ Anc x m := by
  classical
  obtain ⟨T,uniform⟩ := Progressions.uniform_time r d hd
  obtain ⟨A,pos,h⟩ := cube_count m hm
  let C := 2^T*A*(T+1)^4
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
    (Nat.pow_pos (by omega))
  refine ⟨C,hc,fun s => ?_⟩
  obtain ⟨ys,l,nd,f⟩ := h ((T+1)*s)
  let valid := fun x => 0 < x ∧ (∃ j, x = r+d*j) ∧ Anc x m
  let xs := (List.range (C*s^4+1)).filter (fun x => decide (valid x))
  have sub : ys ⊆ images xs T := by
    intro y hy
    obtain ⟨u,b,g⟩ := f y hy
    obtain ⟨j,t,lt,e⟩ := uniform y u
    let x := r+d*j
    have ax : Anc x m := Anc.trans ⟨t,e⟩ g
    have v : 0 < x := by
      by_cases z : x = 0
      · obtain ⟨i,p⟩ := ax
        rw [z] at p
        have h0 : ∀ a, run 0 a = 0 := by
          intro a
          induction a with
          | zero => rfl
          | succ a ih => exact ih
        rw [h0] at p
        omega
      · omega
    have bound : x ≤ C*s^4 := by
      have a := input_bound (r+d*j) t
      rw [e] at a
      apply Nat.le_trans a
      have k := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) lt) b
      rw [Nat.mul_pow] at k
      unfold C
      simp only [Nat.mul_assoc] at k ⊢
      exact k
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,
      List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),e⟩⟩
    exact decide_eq_true (show valid x from ⟨v,⟨j,rfl⟩,ax⟩)
  have size := Nat.le_trans l (nd.length_le_of_subset sub)
  rw [images_length,Nat.mul_pow,Nat.pow_succ (T+1) 2,Nat.mul_comm _ (T+1),Nat.mul_assoc] at size
  refine ⟨xs,?_,List.filter_sublist.nodup List.nodup_range,?_⟩
  · have a := Nat.le_of_mul_le_mul_left size (by omega)
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < T+1) (n:=2))) a
  intro x hx
  obtain ⟨a,b⟩ := List.mem_filter.mp hx
  obtain ⟨p,j,w⟩ := (of_decide_eq_true b : valid x)
  exact ⟨p,Nat.le_of_lt_succ (List.mem_range.mp a),j,w⟩

theorem bad_in_progression (bad : ¬ Conjecture) (r d : Nat) (hd : 0 < d) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat,
      s^3 ≤ xs.length ∧ exceptions (C*s^4) xs ∧ ∀ x ∈ xs, ∃ j, x = r+d*j := by
  obtain ⟨j,_,no⟩ := (Progressions.mixed bad 1 3 0 (by decide)).2
  obtain ⟨C,c,h⟩ := progression_count r d (1+3*j) hd (by omega)
  refine ⟨C,c,fun s => ?_⟩
  obtain ⟨xs,l,n,f⟩ := h s
  refine ⟨xs,l,⟨n,fun x hx => ?_⟩,fun x hx => (f x hx).2.2.1⟩
  obtain ⟨p,b,_,t,e⟩ := f x hx
  exact ⟨p,b,fun win => no (e ▸ Progressions.forward x t win)⟩

-- A computable test. Count positive members of the progression up to
-- N whose first T steps have not yet visited 1.
def unresolved (r d N T : Nat) :=
  (List.range (N+1)).filter fun x =>
    decide (0 < x ∧ r ≤ x ∧ (x-r)%d = 0) && !hitsWithin x T

theorem hits_complete (x : Nat) (h : ReachesOne x) :
    ∃ t, ∀ T ≥ t, hitsWithin x T = true := by
  induction h with
  | one =>
    refine ⟨0,fun T _ => ?_⟩
    cases T <;> simp [hitsWithin]
  | back _ ih =>
    obtain ⟨t,f⟩ := ih
    refine ⟨t+1,fun T l => ?_⟩
    cases T with
    | zero => omega
    | succ T => simp [hitsWithin,f T (by omega)]

theorem clears (yes : Conjecture) (N : Nat) :
    ∃ t, ∀ T ≥ t, ∀ x, 0 < x → x ≤ N → hitsWithin x T = true := by
  induction N with
  | zero => exact ⟨0,fun _ _ _ a b => False.elim (by omega)⟩
  | succ N ih =>
    obtain ⟨t,f⟩ := ih
    obtain ⟨u,g⟩ := hits_complete _ (yes (N+1) (by omega))
    refine ⟨t+u,fun T l x p b => ?_⟩
    by_cases h : x = N+1
    · subst x; exact g T (by omega)
    · exact f T (by omega) x p (by omega)

theorem unavoidable (no : ¬ Conjecture) (r d : Nat) (hd : 0 < d) :
    ∃ C : Nat, 0 < C ∧ ∀ s N T : Nat, C*s^4 ≤ N →
      s^3 ≤ (unresolved r d N T).length := by
  obtain ⟨C,c,f⟩ := bad_in_progression no r d hd
  refine ⟨C,c,fun s N T bound => ?_⟩
  obtain ⟨xs,l,⟨nd,w⟩,sub⟩ := f s
  apply Nat.le_trans l
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨p,b,fail⟩ := w _ hx
  obtain ⟨j,e⟩ := sub _ hx
  have late : hitsWithin x T = false :=
    Bool.eq_false_iff.mpr (fun h => fail (hitsWithin_sound x T h))
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  have rem : (x-r)%d = 0 := by rw [e,Nat.add_sub_cancel_left,Nat.mul_mod_right]
  simp [p,show r ≤ x by omega,rem,late]

/-- For any one fixed progression, it suffices to pass tests at arbitrarily
    large scales k. For a = 1, fewer than k³ members up to k⁵ may be
    unresolved. The time limit T is free to depend on k. -/
theorem tests_iff (r d a : Nat) (hd : 0 < d) :
    Conjecture ↔ ∀ B : Nat, ∃ k ≥ B, ∃ T : Nat,
      (unresolved r d (k^(4*a+1)) T).length < k^(3*a) := by
  constructor
  · intro yes B
    obtain ⟨t,f⟩ := clears yes ((B+1)^(4*a+1))
    refine ⟨B+1,by omega,t,?_⟩
    have e : unresolved r d ((B+1)^(4*a+1)) t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨b,h⟩ := List.mem_filter.mp hx
      have l := Nat.le_of_lt_succ (List.mem_range.mp b)
      have p := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
      simp [f t (Nat.le_refl _) x p l] at h
    rw [e,List.length_nil]
    exact Nat.pow_pos (by omega)
  · intro tests
    apply Classical.byContradiction
    intro no
    obtain ⟨C,_,h⟩ := unavoidable no r d hd
    obtain ⟨k,l,T,f⟩ := tests C
    have b : C*(k^a)^4 ≤ k^(4*a+1) := by
      rw [← Nat.pow_mul,Nat.mul_comm a 4,Nat.pow_succ,Nat.mul_comm C]
      exact Nat.mul_le_mul_left _ l
    have c := h (k^a) _ T b
    rw [← Nat.pow_mul,Nat.mul_comm a 3] at c
    exact Nat.not_lt_of_ge c f

end Collatz.Forest
