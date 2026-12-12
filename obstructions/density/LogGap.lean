import obstructions.neighbors.Boundaries

/-!
A logarithmic neighbor criterion. The estimates for changes and minority
outcomes are unconditional implications. The final reduction takes the
fixed-target density input as an explicit hypothesis.
-/
namespace Collatz.LogGap
open Boundaries Forest

def Test := ∃ C : Nat, ∀ k ≥ 4, ∃ T : Nat, k^2*score (2^k) T ≤ C*2^k

theorem square_step (k : Nat) (l : 4 ≤ k) : 16*(k+1)^2 ≤ 25*k^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
    Nat.mul_comm j 4]
  omega

theorem square (k : Nat) (l : 4 ≤ k) : k^2 ≤ 2^k := by
  induction l with
  | refl => decide
  | @step k h ih =>
    have := square_step k h
    rw [Nat.succ_eq_add_one,show 2^(k+1) = 2*2^k from Nat.pow_succ']
    omega

def Dyadic := ∃ C : Nat, ∀ k ≥ 4, k^2*changes (2^k) ≤ C*2^k

theorem dyadic (test : Test) : Dyadic := by
  obtain ⟨A,f⟩ := test
  let C := 16*(A+1+changes (2^4))
  refine ⟨C,fun k l => ?_⟩
  induction l with
  | refl => unfold C; omega
  | @step k l ih =>
    obtain ⟨T,h⟩ := f k l
    have e := Nat.mul_le_mul_left (k^2) (island_bound (2^k) T)
    rw [Nat.mul_add,Nat.mul_one] at e
    have b := square k l
    have p := Nat.mul_le_mul_right (changes (2^k)+2*islands (2^k)) (square_step k l)
    rw [Nat.mul_assoc,Nat.mul_assoc 25,Nat.mul_add (k^2),Nat.mul_left_comm (k^2) 2] at p
    have c : 16*(A*2^k+2^k) ≤ C*2^k := by
      unfold C
      rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.one_mul]
      omega
    rw [Nat.succ_eq_add_one,show 2^(k+1) = 2*2^k from Nat.pow_succ',refinement,Nat.mul_left_comm C 2]
    omega

theorem uniform_of_dyadic (test : Dyadic) :
    ∃ C : Nat, ∀ k ≥ 4, ∀ N ≥ 2^k, k^2*changes (3*N) ≤ C*N := by
  obtain ⟨A,f⟩ := test
  refine ⟨A*6,fun k l N h => ?_⟩
  let i := (3*N).log2
  have p := Nat.pow_pos (by decide : 0 < 2) (n:=k)
  have a : 2^i ≤ 3*N := Nat.log2_self_le (by omega)
  have b : 3*N < 2^(i+1) := Nat.lt_log2_self
  have d : k ≤ i+1 := Nat.le_of_not_gt (fun e =>
    Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt e)) (by omega))
  have g : changes (3*N) ≤ changes (2^(i+1)) := by
    have w := split_total edge 0 (3*N) (2^(i+1)-3*N)
    rw [Nat.add_sub_of_le (Nat.le_of_lt b)] at w
    unfold changes; omega
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left d 2) g)
  apply Nat.le_trans (f _ (by omega))
  rw [Nat.mul_assoc,Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem uniform (test : Test) :
    ∃ C : Nat, ∀ k ≥ 4, ∀ N ≥ 2^k, k^2*changes (3*N) ≤ C*N :=
  uniform_of_dyadic (dyadic test)

-- The normalized error at scale k is O(1/k²). Its entire tail
-- costs O(1/k), via 1/k² ≤ 2/k - 2/(k+1).
theorem tail (C : Nat) (f : ∀ k ≥ 4, ∀ N ≥ 2^k, k^2*changes (3*N) ≤ C*N)
    (b : Nat) (base : b = 2 ∨ b = 3) (t k N : Nat) (l : 4 ≤ k) (p : 2^k ≤ N) :
    k*total (cost b t) 0 N ≤ 12*C*N*b^t := by
  induction t generalizing k N with
  | zero =>
    have e : cost b 0 = fun _ => 0 := by funext x; rfl
    simp [e,sum_constant]
  | succ t ih =>
    have u : 2 ≤ b := by omega
    have d := ih (k+1) (b*N) (by omega) (by
      rw [Nat.pow_succ']; exact Nat.mul_le_mul u p)
    have a := Nat.mul_le_mul_left (k^2) (error_sum b N base)
    rw [Nat.mul_left_comm] at a
    have e := Nat.le_trans a (Nat.mul_le_mul_left 6 (f _ l _ p))
    have w := Nat.mul_le_mul_left (b^t) e
    rw [Nat.mul_left_comm] at w
    let B := 12*C*N*b^(t+1)
    have g : (k+1)*total (cost b t) 0 (b*N) ≤ B :=
      Nat.le_trans d (Nat.le_of_eq (by unfold B; rw [Nat.pow_succ]; ac_rfl))
    have q : 2*(k^2*(b^t*total (err b) 0 N)) ≤ B := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 w)
      unfold B
      rw [Nat.pow_succ,← Nat.mul_assoc (12*C*N)]
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < b by omega))
      rw [show 12 = 2*6 by decide]
      exact Nat.le_of_eq (by ac_rfl)
    have z := Nat.mul_le_mul_right (b^t*total (err b) 0 N)
      (Nat.mul_le_mul_right k (show k+1 ≤ 2*k by omega))
    rw [Nat.mul_assoc 2,← Nat.pow_two,Nat.mul_assoc 2 (k^2)] at z
    rw [cost_sum]
    change _ ≤ B
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
    rw [Nat.mul_add k,Nat.mul_add,Nat.mul_left_comm (k+1) k,← Nat.mul_assoc (k+1) k]
    have r := Nat.mul_le_mul_left k g
    rw [Nat.succ_mul k B]
    omega

noncomputable def fee (t x : Nat) := 3^t*cost 2 t x + 2^t*cost 3 t x

theorem cheap {C k N : Nat} (l : 4 ≤ k) (p : 2^k ≤ N)
    (f : ∀ k ≥ 4, ∀ N ≥ 2^k, k^2*changes (3*N) ≤ C*N)
    (t : Nat) (xs : List Nat) (nd : xs.Nodup) (lt : ∀ x ∈ xs, x < N)
    (many : 192*C*N < k*xs.length) :
    ∃ x ∈ xs, 8*cost 2 t x < 2^t ∧ 8*cost 3 t x < 3^t := by
  have a := Nat.mul_le_mul_left (3^t) (tail C f 2 (.inl rfl) t k N l p)
  have b := Nat.mul_le_mul_left (2^t) (tail C f 3 (.inr rfl) t k N l p)
  have u : k*total (fee t) 0 N ≤ 24*C*N*6^t := by
    unfold fee
    rw [sum_plus,sum_scale,sum_scale,Nat.mul_add,Nat.mul_left_comm k,
      Nat.mul_left_comm k (2^t)]
    apply Nat.le_trans (Nat.add_le_add a b)
    rw [show 6^t = 2^t*3^t by rw [← Nat.mul_pow],
       show 24 = 12+12 by decide,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.le_of_eq (by ac_rfl)
  apply Classical.byContradiction
  intro no
  have low (ys : List Nat) (sub : ys ⊆ xs) :
      ys.length*6^t ≤ 8*(ys.map (fee t)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have s := ih (fun _ m => sub (by simp [m]))
      have d : 6^t ≤ 8*fee t y := by
        unfold fee
        rw [show 6^t = 2^t*3^t by rw [← Nat.mul_pow],Nat.mul_add,
          Nat.mul_left_comm 8,Nat.mul_left_comm 8 (2^t)]
        by_cases w : 8*cost 2 t y < 2^t
        · have g := Nat.le_of_not_gt (fun h => no ⟨y,sub (by simp),w,h⟩)
          exact Nat.le_trans (Nat.mul_le_mul_left _ g) (Nat.le_add_left ..)
        rw [Nat.mul_comm (2^t) (3^t)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_gt w)) (Nat.le_add_right ..)
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]; omega
  have e := Nat.mul_le_mul_left k (Nat.le_trans (low xs (fun _ h => h))
    (Nat.mul_le_mul_left 8 (sum_total xs _ N nd lt)))
  rw [Nat.mul_left_comm k 8] at e
  have w := Nat.mul_lt_mul_of_pos_right many (Nat.pow_pos (by decide : 0 < 6) (n:=t))
  rw [Nat.mul_assoc k,show 192 = 8*24 by decide,Nat.mul_assoc 8,Nat.mul_assoc 8,
    Nat.mul_assoc 8] at w
  omega

def Group (xs : List Nat) (N : Nat) (v : Bool) :=
  xs.Nodup ∧ ∀ x ∈ xs, N ≤ x ∧ x < 2*N ∧ color x = v

theorem minority_of_dyadic (test : Dyadic) :
    ∃ C : Nat, ∀ k ≥ 4, ∀ N ≥ 2^k, ∀ xs ys,
      Group xs N true → Group ys N false →
      k*xs.length ≤ C*N ∨ k*ys.length ≤ C*N := by
  obtain ⟨C,f⟩ := uniform_of_dyadic test
  refine ⟨192*C*2,fun k l N p xs ys ⟨d,h⟩ ⟨e,g⟩ => ?_⟩
  have pos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) p
  obtain ⟨t,scale⟩ := align (2*N) (by omega)
  rw [Nat.mul_assoc (192*C)]
  by_cases a : k*xs.length ≤ 192*C*(2*N)
  · exact .inl a
  right
  apply Nat.le_of_not_gt
  intro b
  have pn : 2^k ≤ 2*N := by omega
  obtain ⟨x,hx,x2,x3⟩ := cheap l pn f t xs d (fun _ m => (h _ m).2.1) (Nat.lt_of_not_ge a)
  obtain ⟨y,hy,y2,y3⟩ := cheap l pn f t ys e (fun _ m => (g _ m).2.1) b
  obtain ⟨px,lx,cx⟩ := h _ hx
  obtain ⟨py,ly,cy⟩ := g _ hy
  rcases Nat.le_total x y with q|q
  · obtain ⟨i,u,j,v,r,s,w,z⟩ := scale x y (by omega) q (by omega) ly
    exact overlap r s w z (by rw [cx,cy]; decide)
      (low_cost (by decide) x2 i u) (low_cost (by decide) y3 j v)
  obtain ⟨i,u,j,v,r,s,w,z⟩ := scale y x (by omega) q (by omega) lx
  exact overlap r s w z (by rw [cy,cx]; decide)
    (low_cost (by decide) y2 i u) (low_cost (by decide) x3 j v)

theorem minority (test : Test) :
    ∃ C : Nat, ∀ k ≥ 4, ∀ N ≥ 2^k, ∀ xs ys,
      Group xs N true → Group ys N false →
      k*xs.length ≤ C*N ∨ k*ys.length ≤ C*N :=
  minority_of_dyadic (dyadic test)

-- Doubling odd starts into a single band preserves distinctness.
theorem lift_exists (N x : Nat) (p : 0 < x) (q : x < N) :
    ∃ i : Nat, N ≤ 2^i*x ∧ 2^i*x < 2*N := by
  by_cases h : N ≤ 2*x
  · exact ⟨1,h,by omega⟩
  obtain ⟨i,u,v⟩ := lift_exists N (2*x) (by omega) (by omega)
  exact ⟨i+1,by rw [Nat.pow_succ,Nat.mul_assoc]; exact u,
    by rw [Nat.pow_succ,Nat.mul_assoc]; exact v⟩
termination_by N-x
decreasing_by omega


-- The ordinary clock retains the even intermediate value 3*x+1.
def ordinary (x : Nat) := if x%2 = 0 then x/2 else 3*x+1

def visits (x m : Nat) := ∃ t, Nat.repeat ordinary t x = m

theorem visits_color {x m : Nat} (h : visits x m) : color x = color m := by
  obtain ⟨t,rfl⟩ := h
  have one (n : Nat) : color (ordinary n) = color n := by
    rw [← step_color n]
    by_cases q : n%2 = 0
    · simp [ordinary,step,q]
    have w : ordinary n = 2*step n := by unfold ordinary step; split <;> omega
    rw [w,even]
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.repeat,one,ih]

def OddHits (xs : List Nat) (N m : Nat) :=
  xs.Nodup ∧ ∀ x ∈ xs, x%2 = 1 ∧ x < N ∧ visits x m

theorem lift_group {xs : List Nat} {N m : Nat} (h : OddHits xs N m) :
    ∃ ys : List Nat, ys.length = xs.length ∧ Group ys N (color m) ∧
      ∀ y ∈ ys, ∃ x ∈ xs, ∃ i : Nat, y = 2^i*x := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp [Group]⟩
  | cons x xs ih =>
    obtain ⟨nd,w⟩ := h
    obtain ⟨o,l,e⟩ := w x (by simp)
    obtain ⟨i,p,q⟩ := lift_exists N x (by omega) l
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    obtain ⟨ys,len,⟨dis,f⟩,src⟩ := ih ⟨d,fun v hv => w v (by simp [hv])⟩
    have fresh : 2^i*x ∉ ys := by
      intro hx
      obtain ⟨z,hz,j,g⟩ := src _ hx
      have u := (w z (by simp [hz])).1
      have := (strip_unique _ _ _ _ o u g).2
      exact ne (this.symm ▸ hz)
    have c : color (2^i*x) = color x := by
      clear fresh q p
      induction i with
      | zero => simp
      | succ i a => rw [Nat.pow_succ',Nat.mul_assoc,even,a]
    refine ⟨2^i*x::ys,by simp [len],⟨List.nodup_cons.mpr ⟨fresh,dis⟩,?_⟩,?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|u
      · exact ⟨p,q,c.trans (visits_color e)⟩
      exact f _ u
    intro v hv
    rcases List.mem_cons.mp hv with rfl|u
    · exact ⟨x,by simp,i,rfl⟩
    obtain ⟨z,hz,j,g⟩ := src _ u
    exact ⟨z,by simp [hz],j,g⟩

def Dense (m : Nat) := ∃ D : Nat, ∀ N ≥ D, ∃ xs : List Nat,
  OddHits xs N m ∧ N ≤ D*xs.length

-- External input, after dropping time limits and absorbing rounding
-- into the constant D. No axioms or external libraries are imported.
def DensityInput := ∀ m : Nat, m%3 ≠ 0 → Dense m

theorem same_outcome_of_dyadic (test : Dyadic) {x y : Nat} (a : Dense x) (b : Dense y)
    (win : ReachesOne x) : ReachesOne y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨C,f⟩ := minority_of_dyadic test
  obtain ⟨A,u⟩ := a
  obtain ⟨B,v⟩ := b
  let k := 4+A+B+C*A+C*B
  have large : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨xs,dx,sx⟩ := u (2^k) (by unfold k at large ⊢; omega)
  obtain ⟨ys,dy,sy⟩ := v (2^k) (by unfold k at large ⊢; omega)
  obtain ⟨us,lx,gx,_⟩ := lift_group dx
  obtain ⟨vs,ly,gy,_⟩ := lift_group dy
  rw [show color x = true by simp [color,win]] at gx
  rw [show color y = false by simp [color,no]] at gy
  have bad (d n : Nat) (bound : C*d < k) (p : 2^k ≤ d*n) : C*2^k < k*n := by
    have pos : 0 < n := by by_cases h : n = 0 <;> simp_all <;> omega
    have e := Nat.mul_le_mul_left C p
    rw [← Nat.mul_assoc] at e
    exact Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_right bound pos)
  have w := f k (by unfold k; omega) (2^k) (Nat.le_refl _) us vs gx gy
  rw [lx,ly] at w
  exact w.elim (Nat.not_le_of_lt (bad A _ (by unfold k; omega) sx))
    (Nat.not_le_of_lt (bad B _ (by unfold k; omega) sy))

theorem same_outcome (test : Test) {x y : Nat} (a : Dense x) (b : Dense y)
    (win : ReachesOne x) : ReachesOne y :=
  same_outcome_of_dyadic (dyadic test) a b win

theorem of_dyadic (density : DensityInput) (test : Dyadic) : Conjecture := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,_,bad⟩ := (Progressions.mixed no 1 3 0 (by decide)).2
  exact bad (same_outcome_of_dyadic test (density 1 (by decide)) (density _ (by omega)) .one)

theorem log_iff (density : DensityInput) : Conjecture ↔ Test := by
  constructor
  · intro yes
    refine ⟨0,fun k _ => ?_⟩
    obtain ⟨t,h⟩ := zero_score yes k
    exact ⟨t,by simp [h]⟩
  exact fun test => of_dyadic density (dyadic test)

end Collatz.LogGap
