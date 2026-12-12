import obstructions.certificate.Certificate

/-!
The minus sign has too many persistent exceptions for the fixed-clock
certificate at every large scale. The table allocates a request between
two odd predecessors. Only the finite inequalities below are trusted
after verification by the kernel.
-/
namespace Mirror.Tail
open Collatz.Distribution

def W (y : Nat) : Nat := (#[
  0, 7260, 2290, 0, 3389, 6860, 0, 10000, 4998,
  0, 9958, 3151, 0, 3663, 5007, 0, 7316, 6856,
  0, 5626, 2479, 0, 4659, 3867, 0, 7824, 5381])[y%27]?.getD 0

def share (y : Nat) : Nat := (#[
  0, 9144, 4861, 0, 4848, 8983, 0, 7211, 4823,
  0, 8960, 7281, 0, 7632, 9211, 0, 4774, 4565,
  0, 7722, 7173, 0, 7271, 7012, 0, 7988, 7613,
  0, 9193, 4104, 0, 3335, 8743, 0, 4516, 4066,
  0, 8410, 6024, 0, 7162, 9163, 0, 3269, 7251,
  0, 6960, 7641, 0, 4590, 7766, 0, 7577, 8019,
  0, 9490, 3347, 0, 4091, 8443, 0, 5939, 3312,
  0, 8715, 4603, 0, 8035, 9502, 0, 4019, 5987,
  0, 8481, 8043, 0, 6011, 8513, 0, 7101, 7141])[y%81]?.getD 0


def first (r : Nat) := #[0,1,4,0,3,2,0,1,2][r%9]?.getD 0
def second (r : Nat) := #[0,5,6,0,5,6,0,3,4][r%9]?.getD 0

def Branch (y x a p : Nat) :=
  0<a ∧ 0<p ∧ p<10000 ∧ 2^a*y+1=3*x ∧ x%3≠0 ∧
  (W y*p)^7*(5*2^a+1)^4 ≤ (10000*W x)^7*15^4

def ok (y a p : Nat) := Branch y ((2^a*y+1)/3) a p

instance (r a p : Nat) : Decidable (ok r a p) := by unfold ok Branch; infer_instance

set_option maxHeartbeats 0 in
theorem table : ∀ i : Fin 81, i.val%3≠0 →
    let r := i.val
    0<W r ∧ W r≤10000 ∧ first r < second r ∧
    ok r (first r) (share r) ∧ ok r (second r) (10000-share r) := by decide +kernel

variable {x y z a b p q k B : Nat}

theorem lift (h : ok (y%81) a p) : ∃ x, Branch y x a p := by
  obtain ⟨l,u,v,e,d,w⟩ := h
  let c := (2^a*(y%81)+1)/3
  let j := 2^a*(y/81)
  have f : 2^a*y+1=3*(c+27*j) := by
    have := congrArg (2^a * ·) (Nat.mod_add_div y 81)
    rw [Nat.mul_add,Nat.mul_left_comm (2^a) 81] at this
    unfold c j
    omega
  have g : W (c+27*j)=W c := by unfold W; rw [Nat.add_mul_mod_self_left]
  have r : W (y%81)=W y := by unfold W; rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]
  refine ⟨_,l,u,v,f,?_,?_⟩
  · change c%3≠0 at d; omega
  · rw [g,← r]; exact w

theorem branches (u : y%3 ≠ 0) : 0<W y ∧ W y≤10000 ∧
    ∃ x z a b p, a<b ∧ Branch y x a p ∧ Branch y z b (10000-p) := by
  obtain ⟨l,v,r,h,g⟩ := table ⟨y%81,by omega⟩ (by
    change y%81%3 ≠ 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)]
    exact u)
  obtain ⟨x,hx⟩ := lift (y:=y) h
  obtain ⟨z,hz⟩ := lift (y:=y) g
  have e : W (y%81) = W y := by unfold W; rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 81)]
  exact ⟨e ▸ l,e ▸ v,x,z,_,_,_,r,hx,hz⟩


theorem fall (a y : Nat) : run (2^a*y) a=y := by
  induction a with
  | zero => simp [run]
  | succ a ih =>
    rw [run,Nat.pow_succ',Nat.mul_assoc,show step (2*(2^a*y))=2^a*y by unfold step; split <;> omega,ih]

theorem Branch.odd (h : Branch y x a p) : x%2=1 := by
  obtain ⟨l,_,_,e,_⟩ := h
  cases a with
  | zero => omega
  | succ a => rw [Nat.pow_succ,Nat.mul_right_comm] at e; omega

theorem Branch.large (h : Branch y x a p) (hy : 5≤y) : 5≤x := by
  have := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<2) h.1)
  have := h.2.2.2.1
  have := h.odd
  omega

theorem Branch.path (h : Branch y x a p) :
    run x a = y ∧ ∀ i, 0<i → i<a → run x i % 2 = 0 := by
  have s : 2*step x + 1 = 3*x := by have := h.odd; unfold step; split <;> omega
  obtain ⟨l,_,_,e,_⟩ := h
  cases a with
  | zero => omega
  | succ a =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have r : step x = 2^a*y := by omega
    constructor
    · rw [run,r,fall]
    intro i hi lt
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le (show i+1≤a by omega)
      rw [run,r,f,Nat.add_right_comm,Nat.pow_succ,Nat.pow_add,
        Nat.mul_assoc,Nat.mul_assoc,fall,Nat.mul_left_comm (2^d)]
      omega

def Fits (y k B : Nat) := 10000^7*k^7*y^4 ≤ B^4*(W y)^7

theorem alloc (h : Branch y x a p) (l : 5≤y) (k : Nat) :
    (W y)^7*(k*p/10000)^7*x^4 ≤ k^7*y^4*(W x)^7 := by
  have est := h.2.2.2.2.2
  have e := h.2.2.2.1
  have r := Nat.pow_le_pow_left (show 15*x ≤ (5*2^a+1)*y by rw [Nat.add_mul,Nat.mul_assoc]; omega) 4
  have s := Nat.pow_le_pow_left (Nat.div_mul_le_self (k*p) 10000) 7
  have t := Nat.mul_le_mul (Nat.mul_le_mul r s) est
  apply Nat.le_of_mul_le_mul_right _ (show 0<15^4*10000^7*p^7*(5*2^a+1)^4 from
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos h.2.1)) (Nat.pow_pos (by omega)))
  simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at t ⊢
  exact t

theorem child (fit : Fits y k B) (h : Branch y x a p) (l : 5≤y) (wy : 0<W y) :
    Fits x (k*p/10000) B := by
  unfold Fits at *
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos wy (n:=7))
  have s := Nat.mul_le_mul_left (10000^7) (alloc h l k)
  have t := Nat.mul_le_mul_right ((W x)^7) fit
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at s t ⊢
  exact Nat.le_trans s t

theorem bound (fit : Fits y k B) (l : 0<k) (w : W y ≤ 10000) : y≤B := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (show 0<10000^7 by decide)
  have a := Nat.mul_le_mul_right (y^4) (Nat.le_mul_of_pos_right (10000^7) (Nat.pow_pos l (n:=7)))
  have b := Nat.mul_le_mul_left (B^4) (Nat.pow_le_pow_left w 7)
  rw [Nat.mul_comm (10000^7) (B^4)]
  exact Nat.le_trans a (Nat.le_trans fit b)


def Anc (x y : Nat) := ∃ i, run x i=y
def Free (y : Nat) := ∀ i, 0<i → run y i ≠ y

theorem Free.back (f : Free y) (r : Anc x y) : Free x := by
  obtain ⟨j,e⟩ := r
  intro i hi g
  apply f i hi
  rw [← e,← run_add,Nat.add_comm,run_add,g]

theorem exclude (f : Free y) (h : Branch y x a p) (r : Anc z x) : z≠y := by
  rintro rfl
  obtain ⟨i,e⟩ := r
  exact f (i+a) (Nat.add_pos_right _ h.1) (by rw [run_add,e,h.path.1])

theorem disjoint {w : Nat} (f : Free y) (l : a<b)
    (h : Branch y x a p) (g : Branch y z b q) (r : Anc w x) (s : Anc w z) : False := by
  obtain ⟨i,e⟩ := r
  obtain ⟨j,d⟩ := s
  have aux {u v : Nat} (m : run w u=y) (n : run w v=y) : v≤u := by
    apply Nat.le_of_not_gt
    intro lt
    apply f (v-u) (by omega)
    rw [← m,← run_add,Nat.add_sub_of_le (by omega),n,m]
  have u : run w (i+a)=y := by rw [run_add,e,h.path.1]
  have v : run w (j+b)=y := by rw [run_add,d,g.path.1]
  have := aux u v
  have := aux v u
  have := h.1
  have even := g.path.2 (i-j) (by omega) (by omega)
  rw [← d,← run_add,Nat.add_sub_of_le (by omega : j≤i),e,h.odd] at even
  contradiction

def Nodes (xs : List Nat) (y B : Nat) :=
  xs.Nodup ∧ ∀ x ∈ xs, x%2=1 ∧ x%3≠0 ∧ x≤B ∧ Anc x y

theorem many (k y B : Nat) (l : 5≤y) (o : y%2=1) (u : y%3≠0)
    (f : Free y) (fit : Fits y k B) :
    ∃ xs : List Nat, k≤xs.length ∧ Nodes xs y B := by
  induction k using Nat.strongRecOn generalizing y with
  | ind k ih =>
    by_cases zero : k=0
    · exact ⟨[],by simp [zero],by simp [Nodes]⟩
    obtain ⟨wy,w,x,z,a,b,p,ab,h,g⟩ := branches u
    have grow {m e j : Nat} (c : Branch y m e j) :=
      ih _ (Collatz.Forest.split_lt (by omega : 0<k) c.2.2.1) m (c.large l) c.odd c.2.2.2.2.1
        (f.back ⟨_,c.path.1⟩) (child fit c l wy)
    obtain ⟨xs,lx,nx,sx⟩ := grow h
    obtain ⟨zs,lz,nz,sz⟩ := grow g
    refine ⟨y :: (xs ++ zs),?_,List.nodup_cons.mpr ⟨?_,?_⟩,?_⟩
    · have eq := congrArg (k * ·) (show p+(10000-p)=10000 by have := h.2.2.1; omega)
      rw [Nat.mul_add] at eq
      rw [List.length_cons,List.length_append]
      omega
    · intro d
      rcases List.mem_append.mp d with r|r
      · exact exclude f h (sx _ r).2.2.2 rfl
      · exact exclude f g (sz _ r).2.2.2 rfl
    · refine List.nodup_append.mpr ⟨nx,nz,?_⟩
      rintro i hi j hj rfl
      exact disjoint f ab h g (sx _ hi).2.2.2 (sz _ hj).2.2.2
    intro v hv
    rcases List.mem_cons.mp hv with rfl|e
    · exact ⟨o,u,bound fit (by omega) w,0,rfl⟩
    rcases List.mem_append.mp e with r|r
    · obtain ⟨c,d,t,i,m⟩ := sx v r
      exact ⟨c,d,t,i+a,by rw [run_add,m,h.path.1]⟩
    · obtain ⟨c,d,t,i,m⟩ := sz v r
      exact ⟨c,d,t,i+b,by rw [run_add,m,g.path.1]⟩


theorem root_free : Free 13 := by
  intro i p
  by_cases q : i≤6
  · have h : ∀ j : Fin 7, 0<j.val → run 13 j.val≠13 := by decide
    exact h ⟨i,by omega⟩ p
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤i)
  rw [run_add,show run 13 6=5 by decide]
  have := orbit_5 j
  omega

theorem lower (m : Nat) :
    ∃ xs : List Nat, 2^(4*m) ≤ xs.length ∧ Nodes xs 13 (2^(7*m+32)) := by
  apply many _ _ _ (by decide) (by decide) (by decide) root_free
  unfold Fits
  rw [Nat.pow_add,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
    show 4*m*7=7*m*4 by omega]
  have a : 10000^7*13^4 ≤ (2^32)^4*(W 13)^7 := by decide +kernel
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 2^(7*m*4)*(10000^7*13^4)))
    (Nat.le_trans (Nat.mul_le_mul_left _ a) (Nat.le_of_eq (by ac_rfl)))


theorem trapped (r : Anc y 13) (t : Nat) : live .minus y t = 1 := by
  obtain ⟨j,e⟩ := r
  have q : ∀ i, run 1 i = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact ih
  have g : Anc y 5 := ⟨j+6, by rw [run_add,e]; decide⟩
  clear e j
  induction t generalizing y with
  | zero =>
    obtain ⟨i,f⟩ := g
    rw [live,ite_eq_right]
    intro h
    subst y; rw [q] at f; contradiction
  | succ t ih =>
    obtain ⟨i,f⟩ := g
    have p : y≠1 := by intro h; subst y; rw [q] at f; contradiction
    rw [live,ite_eq_right p]
    apply ih
    cases i with
    | zero =>
      change y=5 at f
      subst y
      exact ⟨2,rfl⟩
    | succ i => exact ⟨i,f⟩

def slot (x : Nat) := if x%3=1 then x/3 else 2*x/3

theorem slot_info (o : x%2=1) (u : x%3≠0) :
    slot x≤x ∧ slot x%4≠1 ∧ (3*slot x+1=x ∨ 3*slot x+1=2*x) := by
  unfold slot
  split <;> omega

theorem inject (o : x%2=1) (u : x%3≠0) (p : y%2=1) (v : y%3≠0)
    (e : slot x=slot y) : x=y := by
  have a := (slot_info o u).2.2
  rw [e] at a
  have := (slot_info p v).2.2
  omega

theorem persistent (o : x%2=1) (u : x%3≠0) (r : Anc x 13) (t : Nat) :
    row .minus t (slot x) = 1 := by
  rw [row,show offset .minus=1 by rfl]
  apply trapped
  rcases (slot_info o u).2.2 with h|h
  · rwa [h]
  rw [h]
  obtain ⟨j,e⟩ := r
  exact ⟨j+1,by rw [run,show step (2*x)=x by unfold step; split <;> omega,e]⟩


theorem pressure {xs : List Nat} (h : Nodes xs 13 B) (t n : Nat) (l : B<4*n) :
    xs.length ≤ fresh .minus n t := by
  let f (i : Nat) := if i%4=offset .minus then 0 else row .minus t i
  have a (ys : List Nat) (s : ys ⊆ xs) (d : ys.Nodup) :
      (ys.map slot).Nodup ∧ ((ys.map slot).map f).sum=ys.length := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨o,u,_,r⟩ := h.2 x (s (by simp))
      obtain ⟨p,q⟩ := List.nodup_cons.mp d
      have sub : ys ⊆ xs := fun _ hy => s (List.mem_cons_of_mem _ hy)
      obtain ⟨b,c⟩ := ih sub q
      have w : slot x ∉ ys.map slot := by
        intro z
        obtain ⟨y,hy,e⟩ := List.mem_map.mp z
        obtain ⟨i,v,_⟩ := h.2 y (sub hy)
        exact p ((inject i v o u e) ▸ hy)
      have e : f (slot x) = 1 :=
        (ite_eq_right (slot_info o u).2.1).trans (persistent o u r t)
      simp only [List.map_cons,List.nodup_cons,List.sum_cons,List.length_cons,c,e]
      exact ⟨⟨w,b⟩,by omega⟩
  obtain ⟨d,e⟩ := a xs (fun _ z => z) h.1
  rw [← e]
  apply Collatz.sum_total _ f _ d
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨o,u,v,_⟩ := h.2 x hx
  exact Nat.lt_of_le_of_lt (slot_info o u).1 (by omega)

theorem eventually_fails (k : Nat) (l : 312≤k) (t : Nat) :
    budget k < fresh .minus (2^k) t := by
  let m := (k-32)/7
  obtain ⟨xs,h,g⟩ := lower m
  have w : 2^(7*m+32) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by unfold m; omega)
  have := Nat.pow_pos (by decide : 0<2) (n:=k)
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_trans h (pressure g t _ (by omega)))
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  unfold m
  omega

end Mirror.Tail
