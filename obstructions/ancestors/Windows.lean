import obstructions.ancestors.Forest

/-!
The aim is to count ancestors *inside* any proportional interval, with
no requirement on the integers below the interval.

Take a small multiplicative step 2^e / 3^j just above 1. Starting with
a suitable doubling of a target, repeated steps cover a factor of two.
An inverse itinerary with the chosen slope can be realized up to an
additive error measured in units of the original target.
-/
namespace Collatz.Windows

open Forest

theorem crossing (x y n m : Nat) (hx : 0 < x) (lt : x < y)
    (start : m ≤ n) (top : n ≤ 2*m) :
    ∃ i ≤ x, x^i*n ≤ y^i*m ∧ y^i*m*x ≤ x^i*n*y := by
  have far : x^x*n ≤ y^x*m := by
    have a := amplify x y x lt
    rw [← Nat.two_mul,Nat.mul_right_comm, Nat.mul_comm _ x] at a
    have d : 2*x^x ≤ y^x := Nat.le_of_mul_le_mul_left a hx
    apply Nat.le_trans (Nat.mul_le_mul_left _ top)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ d
  suffices ∀ b, x^b*n ≤ y^b*m →
      ∃ i ≤ b, x^i*n ≤ y^i*m ∧ y^i*m*x ≤ x^i*n*y from this x far
  intro b
  induction b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    intro l
    refine ⟨0,by omega,by simpa using l,?_⟩
    simpa using Nat.mul_le_mul start (Nat.le_of_lt lt)
  | succ b ih =>
    intro h
    by_cases t : x^b*n ≤ y^b*m
    · obtain ⟨i,l,a,c⟩ := ih t
      exact ⟨i,by omega,a,c⟩
    refine ⟨b+1,Nat.le_refl _,h,?_⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (y^b) y m,
        Nat.mul_right_comm (x^b) x n,Nat.mul_right_comm _ y x]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

def Close (b x y : Nat) := b*y ≤ (b+1)*x

theorem close_bins {a b c d B : Nat} (hd : 0 < d)
    (l : b ≤ a) (e : B*a/b = B*c/d) : Close B (a*d) (c*b) := by
  have t := Nat.lt_mul_div_succ (B*c) hd
  rw [← e,Nat.mul_succ] at t
  have g := Nat.mul_div_le (B*a) b
  have r := Nat.mul_le_mul_left b (Nat.le_of_lt t)
  rw [Nat.left_distrib,Nat.mul_left_comm b d] at r
  have s := Nat.add_le_add (Nat.mul_le_mul_left d g) (Nat.mul_le_mul_right d l)
  unfold Close
  rw [Nat.succ_mul]
  have z := Nat.le_trans r s
  simp only [Nat.mul_comm,Nat.mul_left_comm] at z ⊢
  exact z

theorem distinct (i j : Nat) (hj : 0 < j) : 2^i ≠ 3^j := by
  cases i with
  | zero =>
    have : 1 < 3^j := Nat.pow_lt_pow_right (by decide : 1 < 3) hj
    omega
  | succ i =>
    have := odd_pow j
    rw [Nat.pow_succ]
    omega

theorem shrink {B x y t : Nat} (h : Close B (t*x) (t*y)) (ht : 0 < t) :
    Close B x y := by
  unfold Close at *
  rw [Nat.mul_left_comm B,Nat.mul_left_comm (B+1)] at h
  exact Nat.le_of_mul_le_mul_left h ht

theorem near_powers (B : Nat) :
    ∃ e j, 3^j < 2^e ∧ Close B (3^j) (2^e) ∨
           2^e < 3^j ∧ Close B (2^e) (3^j) := by
  let f := fun i : Nat => (3^i).log2
  have pos (i : Nat) : 0 < 3^i := Nat.pow_pos (by decide)
  have low (i : Nat) : 2^(f i) ≤ 3^i := Nat.log2_self_le (Nat.ne_of_gt (pos i))
  have bound (i : Nat) : B*3^i/2^(f i) ≤ B*2 := by
    have l : 3^i < 2^(f i+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.mul_comm] at l
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.succ_mul,Nat.mul_assoc]
    have := Nat.mul_le_mul_left B (Nat.le_of_lt l)
    have : 0 < 2^(f i) := Nat.pow_pos (by decide)
    omega
  obtain ⟨i,k,lt,_,same⟩ := pigeon (B*2) (fun i => B*3^i/2^(f i)) (fun i _ => bound i)
  have mono : f i ≤ f k := (Nat.le_log2 (Nat.ne_of_gt (pos k))).mpr
    (Nat.le_trans (low i) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le mono
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have c := close_bins (Nat.pow_pos (by decide)) (low i) same
  have d := close_bins (Nat.pow_pos (by decide)) (low k) (Eq.symm same)
  have a : 3^i*2^(f k) = (3^i*2^(f i))*2^e := by rw [he,Nat.pow_add,Nat.mul_assoc]
  have b : 3^k*2^(f i) = (3^i*2^(f i))*3^j := by rw [hj,Nat.pow_add,Nat.mul_right_comm]
  rw [a,b] at c d
  have hp := Nat.mul_pos (pos i) (Nat.pow_pos (by decide : 0 < 2) (n:=f i))
  refine ⟨e,j,?_⟩
  rcases Nat.lt_or_gt_of_ne (distinct e j (by omega)) with l | l
  · exact .inr ⟨l,shrink c hp⟩
  · exact .inl ⟨l,shrink d hp⟩

-- If the close pair points in the wrong direction, multiply its
-- reciprocal by two and take enough small steps to approach one.
theorem ratio (B : Nat) : ∃ e j, 3^j < 2^e ∧ Close B (3^j) (2^e) := by
  obtain ⟨e,j,h|⟨lt,c⟩⟩ := near_powers B
  · exact ⟨e,j,h⟩
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  obtain ⟨i,_,l,r⟩ := crossing _ _ 2 1 hp lt (by decide) (by decide)
  cases i with
  | zero => simp at l
  | succ i =>
    simp only [Nat.pow_succ _ i,Nat.mul_one] at l r
    rw [Nat.mul_right_comm _ (3^j) (2^e),Nat.mul_right_comm _ (2^e) 2,
      Nat.mul_assoc,Nat.mul_assoc] at r
    have d := Nat.le_of_mul_le_mul_right r (Nat.mul_pos hp (Nat.lt_trans hp lt))
    have z : 3^(j*i) ≤ 2^(e*i+1) := by
      rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_mul]; exact d
    have ne : 2^(e*i+1) ≠ 3^(j*i) := by
      have := odd_pow (j*i)
      rw [Nat.pow_succ]
      omega
    refine ⟨_,_,Nat.lt_of_le_of_ne z (Ne.symm ne),?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_mul]
    unfold Close at *
    rw [Nat.mul_right_comm _ (2^e) 2] at l
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = B*((2^e)^i*2*2^e) := by ac_rfl
      _ ≤ B*((3^j)^i*3^j) := Nat.mul_le_mul_left _ l
      _ = (3^j)^i*(B*3^j) := by ac_rfl
      _ ≤ (3^j)^i*((B+1)*2^e) := Nat.mul_le_mul_left _ c
      _ = _ := by ac_rfl

-- An odd predecessor with at least two and at most six shortcut
-- steps. The loss of one unit in the lower bound is stable under
-- composition because 2^a ≥ 4.
theorem predecessor (x : Nat) (u : x%3 ≠ 0) :
    ∃ a y, 2 ≤ a ∧ a ≤ 6 ∧ y%3 ≠ 0 ∧ run y a = x ∧ odds y a = 1 ∧
      2^a*(x-1) ≤ 3*(y-1) ∧ 3*y ≤ 2^a*x := by
  obtain ⟨_,_,_,_,_,c,_⟩ := table ⟨x%729,by omega⟩ (by
    change x%729%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729)]
    exact u)
  obtain ⟨y,h⟩ := lift_check (y := x) c
  have range : ∀ i : Fin 9, i.val%3 ≠ 0 →
      2 ≤ second i.val ∧ second i.val ≤ 6 := by decide
  have r := range ⟨x%729%9,by omega⟩ (by
    change x%729%9%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729)]
    exact u)
  change 2 ≤ second (x%729%9) ∧ second (x%729%9) ≤ 6 at r
  have eq (z : Nat) : second (z%9) = second z := by unfold second; rw [Nat.mod_mod]
  rw [eq] at r
  have f := h.path.1
  have oo := h.odd
  obtain ⟨_,_,_,e,hy,_⟩ := h
  change 2^(second (x%729))*x = 3*y+1 at e
  have l : 4 ≤ 2^(second (x%729)) := Nat.pow_le_pow_right (by decide : 0 < 2) r.1
  refine ⟨_,y,r.1,r.2,hy,f,?_,?_,?_⟩
  · have s := Progressions.odd_step y oo
    generalize second (x%729) = a at e r ⊢
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.pow_succ,Nat.mul_right_comm] at e
      rw [odds,oo,show step y = 2^a*x by omega,(fall _ _).2]
  · rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]; omega
  · omega

theorem realize (x j t : Nat) (u : x%3 ≠ 0) (ht : 6*j ≤ t) :
    ∃ z, z%3 ≠ 0 ∧ run z t = x ∧ odds z t = j ∧ 2^t*(x-1) ≤ 3^j*z ∧ 3^j*z ≤ 2^t*x := by
  induction j generalizing x t with
  | zero =>
    refine ⟨2^t*x,?_,(fall t x).1,(fall t x).2,?_,?_⟩
    · intro v
      exact u (Nat.mod_eq_zero_of_dvd ((Progressions.unit3 (Progressions.pow_unit t)).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero v)))
    · simp only [Nat.pow_zero,Nat.one_mul]; exact Nat.mul_le_mul_left _ (by omega)
    · simp
  | succ j ih =>
    obtain ⟨a,y,_,b,uy,r,od,l,g⟩ := predecessor x u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ t by omega)
    obtain ⟨z,uz,e,o,h,f⟩ := ih y k uy (by omega)
    refine ⟨z,uz,by rw [Nat.add_comm,run_add,e,r],?_,?_,?_⟩
    · rw [Nat.add_comm,odds_add,o,e,od]

    · rw [Nat.pow_add 2 a k,Nat.pow_succ 3 j]
      have m := Nat.mul_le_mul_left (2^k) l
      have n := Nat.mul_le_mul_left 3 h
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at m n ⊢
      exact Nat.le_trans m n
    · rw [Nat.pow_add 2 a k,Nat.pow_succ 3 j]
      have m := Nat.mul_le_mul_left (2^k) g
      have n := Nat.mul_le_mul_left 3 f
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at m n ⊢
      exact Nat.le_trans n m

theorem doubles (x N D : Nat) (hx : 0 < x) (le : 2^D*x ≤ N) :
    ∃ h ≥ D, 2^h*x ≤ N ∧ N ≤ 2*(2^h*x) := by
  let h := (N/x).log2
  have d := (Nat.le_div_iff_mul_le hx).mpr le
  have p := Nat.pow_pos (by decide : 0 < 2) (n:=D)
  have ne : N/x ≠ 0 := by omega
  refine ⟨h,(Nat.le_log2 ne).mpr d,(Nat.le_div_iff_mul_le hx).mp (Nat.log2_self_le ne),?_⟩
  have f := (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_log2_self (n:=N/x))
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at f
  exact Nat.le_of_lt f

-- Compounding two relative errors of at most 1/(3b) costs at most 1/b.
theorem compound {b N z S x : Nat} (hb : 0 < b) (hx : 3*b+1 ≤ x)
    (lo : S*(x-1) ≤ (3*b+1)*N) (hi : 3*b*z ≤ S*x) :
    b*z ≤ (b+1)*N := by
  have h : (3*b+1)*x ≤ 3*(b+1)*(x-1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hx
    rw [show 3*b+1+i-1 = 3*b+i by omega]
    grind
  have a := Nat.mul_le_mul_right (x-1) hi
  have c := Nat.mul_le_mul_right x lo
  have d := Nat.mul_le_mul_right N h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3)
    (show 0 < x-1 by omega))
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at a c d ⊢
  exact Nat.le_trans a (Nat.le_trans c d)

theorem aim {e j b x N : Nat} (hb : 0 < b) (hx : 3*b+1 ≤ x)
    (lt : 3^j < 2^e) (c : Close (3*b) (3^j) (2^e))
    (large : 2^(6*(j*3^j))*x ≤ N) :
    ∃ t d, d ≤ j*3^j ∧ 6*d ≤ t ∧
      3^d*N ≤ 2^t*(x-1) ∧ 3*b*(2^t*(x-1)) ≤ 3^d*((3*b+1)*N) := by
  obtain ⟨h,hh,l,r⟩ := doubles (x-1) N (6*(j*3^j)) (by omega)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le x 1)) large)
  have pos : 0 < 3^j := Nat.pow_pos (by decide)
  obtain ⟨i,f,a,g⟩ := crossing _ _ _ _ pos lt l r
  have k := Nat.mul_le_mul_left j f
  refine ⟨e*i+h,j*i,k,by omega,?_,?_⟩
  · rw [Nat.pow_mul,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
    exact a
  · rw [Nat.pow_add,Nat.pow_mul,Nat.pow_mul,Nat.mul_assoc ((2^e)^i)]
    unfold Close at c
    apply Nat.le_of_mul_le_mul_right _ pos
    have m := Nat.mul_le_mul_left (3*b) g
    have n := Nat.mul_le_mul_left ((3^j)^i*N) c
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at m n ⊢
    exact Nat.le_trans m n

theorem land {b x N : Nat} (hb : 0 < b) (hx : 3*b+1 ≤ x)
    (u : x%3 ≠ 0) {e j : Nat} (lt : 3^j < 2^e)
    (c : Close (3*b) (3^j) (2^e)) (large : 2^(6*(j*3^j))*x ≤ N) :
    ∃ z t, z%3 ≠ 0 ∧ run z t = x ∧ odds z t ≤ j*3^j ∧ N ≤ z ∧ b*z ≤ (b+1)*N := by
  obtain ⟨t,d,p,l,f,g⟩ := aim hb hx lt c large
  obtain ⟨z,uz,w,r,h,i⟩ := realize x d t u l
  have pos : 0 < 3^d := Nat.pow_pos (by decide)
  refine ⟨z,t,uz,w,by omega,Nat.le_of_mul_le_mul_left (Nat.le_trans f h) pos,?_⟩
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm (3^d) b,Nat.mul_left_comm (3^d) (b+1)]
  apply compound hb hx (S := 3*b*2^t)
  · rw [Nat.mul_assoc,Nat.mul_left_comm (3*b+1)]
    exact g
  · rw [Nat.mul_assoc (3*b) (2^t)]
    exact Nat.mul_le_mul_left _ i

-- Two different odd targets on the same trajectory consume different
-- numbers of odd steps. This controls collisions even at different times.
theorem distinct_hits {z i j : Nat} (a : run z i%2 = 1) (b : run z j%2 = 1)
    (e : odds z i = odds z j) : i = j := by
  have aux {x y : Nat} (u : run z x%2 = 1) (h : odds z x = odds z y) : y ≤ x := by
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ y by omega)
    rw [Nat.add_right_comm,Nat.add_assoc,odds_add z x (d+1),odds,u] at h
    omega
  have := aux a e
  have := aux b e.symm
  omega

noncomputable def target (z i : Nat) : Nat := by
  classical
  exact if h : ∃ t, run z t%2 = 1 ∧ odds z t = i then run z h.choose else 0

theorem target_eq (z t : Nat) (o : run z t%2 = 1) :
    target z (odds z t) = run z t := by
  have h : ∃ i, run z i%2 = 1 ∧ odds z i = odds z t := ⟨t,o,rfl⟩
  rw [target,dite_eq_left h,distinct_hits h.choose_spec.1 o h.choose_spec.2]

noncomputable def pool (zs : List Nat) (J : Nat) :=
  zs.flatMap fun z => (List.range (J+1)).map (target z)

theorem pool_length (zs : List Nat) (J : Nat) :
    (pool zs J).length = (J+1)*zs.length := by
  induction zs with
  | nil => simp [pool]
  | cons z zs ih =>
    unfold pool at *
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
      ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

def Inside (b N z : Nat) := N ≤ z ∧ b*z ≤ (b+1)*N

/-- Uniform in the location of the interval. The constant C depends
    on the relative width 1/b and target m. -/
theorem local_count (b m : Nat) (hb : 0 < b) (hm : m%3 ≠ 0) :
    ∃ C : Nat, 0 < C ∧ ∀ s N : Nat, C*s^4 ≤ N →
      ∃ zs : List Nat, s^3 ≤ zs.length ∧ zs.Nodup ∧
        ∀ z ∈ zs, Inside b N z ∧ z%3 ≠ 0 ∧ Anc z m := by
  classical
  obtain ⟨e,j,lt,c⟩ := ratio (3*b)
  let J := j*3^j
  obtain ⟨A,ha,f⟩ := progression_count (6*b+1) 6 m (by decide) hm
  let C := 2^(6*J)*A*(J+1)^4
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) ha)
    (Nat.pow_pos (by omega))
  refine ⟨C,hc,fun s N bound => ?_⟩
  obtain ⟨xs,l,nd,u⟩ := f ((J+1)*s)
  let zs := (List.range ((b+1)*N+1)).filter (fun z => decide (Inside b N z ∧ z%3 ≠ 0 ∧ Anc z m))
  have sub : xs ⊆ pool zs J := by
    intro x hx
    obtain ⟨_,h,⟨a,r⟩,g⟩ := u x hx
    have big : 2^(6*J)*x ≤ N := by
      have k := Nat.mul_le_mul_left (2^(6*J)) h
      rw [Nat.mul_pow] at k
      apply Nat.le_trans _ bound
      unfold C
      simp only [Nat.mul_assoc] at k ⊢
      exact k
    obtain ⟨z,t,uz,w,o,h1,h2⟩ := land hb (by omega : 3*b+1 ≤ x) (by omega) lt c big
    have az := Anc.trans (show Anc z x from ⟨t,w⟩) g
    have mem : z ∈ zs := List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_mul_of_pos_left z hb) h2)),
      decide_eq_true (show Inside b N z ∧ z%3 ≠ 0 ∧ Anc z m from ⟨⟨h1,h2⟩,uz,az⟩)⟩
    exact List.mem_flatMap.mpr ⟨z,mem,List.mem_map.mpr
      ⟨odds z t,List.mem_range.mpr (Nat.lt_succ_of_le o),
        (target_eq z t (by omega)).trans w⟩⟩
  have size := Nat.le_trans l (nd.length_le_of_subset sub)
  rw [pool_length,Nat.mul_pow,Nat.pow_succ (J+1) 2,Nat.mul_comm ((J+1)^2) (J+1),Nat.mul_assoc] at size
  have a := Nat.le_of_mul_le_mul_left size (by omega)
  exact ⟨zs,Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < J+1) (n:=2))) a,
    List.filter_sublist.nodup List.nodup_range,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩

end Collatz.Windows
