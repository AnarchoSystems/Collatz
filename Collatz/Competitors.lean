import Collatz.MaximalMirror

namespace Collatz.Maximal
open Family

theorem floor5 {z s t : Nat} (e : Mirror.run z s = Mirror.run 5 t) : 5 ≤ z := by
  apply Nat.le_of_not_gt; intro l
  have sm (i : Nat) : Mirror.run z i < 5 := by
    clear e
    induction i generalizing z with
    | zero => exact l
    | succ i ih => apply ih (z:=Mirror.step z); unfold Mirror.step; split <;> omega
  have h := sm s
  rw [e] at h
  have := Mirror.orbit_5 t
  omega

private theorem padMirror (z n s : Nat) :
    Mirror.run (2^n*z) (n+s)=Mirror.run z s ∧
    Mirror.odds (2^n*z) (n+s)=Mirror.odds z s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_add,Mirror.run,Mirror.odds]
    simpa [Mirror.step] using ih

/-- Extending the shorter trajectory by initial halvings compares
the two odd counts along paths meeting on the mirror cycle. -/
theorem mirror_allowance {z s t d : Nat} (l : s≤t)
    (e : Mirror.run z s = Mirror.run 5 t)
    (a : Mirror.odds 5 t=Mirror.odds z s+d) :
    2^(t-s)*z ≤ 5*3^d := by
  have p := padMirror z (t-s) s
  rw [Nat.sub_add_cancel l] at p
  have h := order (x:=5) (Or.inl rfl) t (p.1.trans e)
  rw [p.2,a,Nat.pow_add,Nat.pow_add] at h
  have f : 2^(t-s)*z*7^d ≤ 5*20^d := by
    apply Nat.le_of_mul_le_mul_right _
      (show 0<20^Mirror.odds z s*7^Mirror.odds z s from
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = 2^(t-s)*z*20^Mirror.odds z s*
      (7^Mirror.odds z s*7^d))) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  apply Nat.le_of_mul_le_mul_right _ (show 0<7^d from Nat.pow_pos (by decide))
  rw [Nat.mul_assoc 5,← Nat.mul_pow]
  exact Nat.le_trans f (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 20≤3*7) _))

/-- Recover a mirror ancestor using the ternary digits common to
the positive endpoint and the negated mirror endpoint. -/
theorem partner {s t k z d : Nat}
    (h : run z s + Mirror.run 5 t = 3^Mirror.odds 5 t*k)
    (a : Mirror.odds 5 t=odds z s+d) :
    ∃ u, Mirror.run u s=Mirror.run 5 t ∧ Mirror.odds u s=odds z s ∧
      z+u=2^s*(3^d*k) := by
  obtain ⟨v,tr,l,c⟩ := NearBudget.actual z s
  have f := affine_trace (b:=1) rfl v tr
  rw [Nat.one_mul,l,c] at f
  have eq := Nat.mul_left_comm (2^s) (3^odds z s) (3^d*k)
  rw [← Nat.mul_assoc (3^odds z s),← Nat.pow_add,← a,← h,Nat.mul_add,f] at eq
  have le : z ≤ 2^s*(3^d*k) :=
    Nat.le_of_mul_le_mul_left (by omega) (show 0<3^odds z s from Nat.pow_pos (by decide))
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le le
  rw [e,Nat.mul_add (3^odds z s)] at eq
  have g := force v u (Mirror.run 5 t) (by rw [l,c]; omega)
  rw [l,c] at g
  exact ⟨u,g.1,g.2,e.symm⟩

theorem short {z s t k : Nat} (l : s≤t)
    (h : run z s + Mirror.run 5 t = 3^Mirror.odds 5 t*k)
    (a : odds z s≤Mirror.odds 5 t) :
    2^t*k ≤ z+5 ∧ (odds z s=Mirror.odds 5 t → s=t) := by
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨u,p,c,f⟩ := partner h r
  have m := mirror_allowance (d:=d) l p (by rw [c,r])
  have b := floor5 p
  have e : 2^(t-s) ≤ 3^d := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0<5)
    rw [Nat.mul_comm _ 5]
    exact Nat.le_trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ b)
      (Nat.le_trans m (Nat.le_of_eq (Nat.mul_comm ..)))
  constructor
  · have g := congrArg (2^(t-s) * ·) f
    rw [Nat.mul_add,← Nat.mul_assoc (2^(t-s)) (2^s),← Nat.pow_add,
      Nat.sub_add_cancel l, Nat.mul_left_comm (2^t)] at g
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^d from Nat.pow_pos (by decide))
    rw [Nat.mul_add]
    have := Nat.mul_le_mul_right z e
    rw [Nat.mul_comm 5] at m
    omega
  intro same
  rw [show d=0 by omega,Nat.pow_zero] at e
  have : t-s<2^(t-s) := Nat.lt_two_pow_self
  omega

theorem suffix {z s a : Nat} (l : a≤odds z s) :
    ∃ i≤s, odds (run z i) (s-i)=a := by
  induction s generalizing z with
  | zero =>
    rw [odds] at l
    exact ⟨0,by omega,by simp [odds]; omega⟩
  | succ s ih =>
    by_cases h : a≤odds (step z) s
    · obtain ⟨i,u,v⟩ := ih h
      exact ⟨i+1,by omega,by rw [Nat.succ_sub_succ_eq_sub,run]; exact v⟩
    rw [odds] at l
    exact ⟨0,Nat.zero_le _,by rw [Nat.sub_zero,run,odds]; omega⟩

/-- No ancestor at any earlier or equal time is smaller. There is
no restriction on the competitor's parity or odd count. -/
theorem deadline {z s t k : Nat} (l : s≤t)
    (h : run z s + Mirror.run 5 t = 3^Mirror.odds 5 t*k) :
    2^t*k ≤ z+5 := by
  by_cases a : odds z s≤Mirror.odds 5 t
  · exact (short l h a).1
  obtain ⟨i,u,v⟩ := suffix (Nat.le_of_not_ge a)
  have f : run (run z i) (s-i)+Mirror.run 5 t=3^Mirror.odds 5 t*k := by
    rw [← run_add,Nat.add_sub_of_le u,h]
  have e := (short (by omega : s-i≤t) f (Nat.le_of_eq v)).2 v
  rw [show i=0 by omega,run,Nat.sub_zero] at v
  omega

private theorem coarse (z s : Nat) :
    2^s*run z s ≤ 3^odds z s*(z+2^s) := by
  induction s generalizing z with
  | zero => simp [run,odds]
  | succ s ih =>
    have step : 2*step z ≤ 3^(z%2)*z+1 := by
      unfold Collatz.step; split
      · rename_i h; rw [h]; omega
      rw [show z%2=1 by omega]; omega
    rw [run,odds,Nat.pow_succ',Nat.mul_assoc,Nat.pow_add,
      Nat.mul_comm (3^(z%2)),Nat.mul_assoc (3^odds (Collatz.step z) s)]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih _))
    rw [Nat.mul_left_comm 2 (3^_),Nat.mul_add,Nat.mul_add (3^(z%2))]
    apply Nat.mul_le_mul_left
    rcases Nat.mod_two_eq_zero_or_one z with e|e
    · unfold Collatz.step; rw [e,ite_eq_left rfl]; omega
    rw [e] at step ⊢
    have := Nat.one_le_two_pow (n:=s)
    omega

/-- A longer, smaller competitor must have more odd steps. -/
theorem longer {z s t k : Nat} (l : t<s) (big : 22≤k)
    (h : run z s + Mirror.run 5 t = 3^Mirror.odds 5 t*k)
    (a : odds z s≤Mirror.odds 5 t) :
    2^t*k ≤ z := by
  let A := 3^Mirror.odds 5 t
  have y := Mirror.orbit_5 t
  have p : 0<A := Nat.pow_pos (by decide)
  have m : A*k ≤ run z s + 10*A := by unfold A at *; omega
  have u := Nat.mul_le_mul_left (2^s) m
  rw [Nat.mul_add, Nat.mul_left_comm (2^s) A,Nat.mul_comm 10,
    Nat.mul_left_comm (2^s) A 10] at u
  have v := Nat.le_trans (coarse z s) (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0<3) a))
  have b : 2^s*k ≤ z+2^s+2^s*10 := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add]; unfold A at *; omega) p
  have r := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [Nat.pow_succ] at r
  have d := Nat.mul_le_mul_right k r
  rw [Nat.mul_right_comm] at d
  have := Nat.mul_le_mul_left (2^s) big
  omega

theorem complement_run {z y i k : Nat} (eq : z+y=2^i*k) (p : 0<y) :
    run z i + Mirror.run y i=3^Mirror.odds y i*k := by
  suffices ∀ z y i, z+y=2^i*k → 0<y → run z i + Mirror.run y i=3^Mirror.odds y i*k from this z y i eq p
  clear eq p z y i
  intro z y i
  induction i generalizing z y k with
  | zero => simp [run,Mirror.run,Mirror.odds]; omega
  | succ i ih =>
    intro eq p
    have e : 2*Mirror.step y + y%2=3^(y%2)*y := by
      unfold Mirror.step
      split
      · rename_i h; rw [h]; omega
      rw [show y%2=1 by omega]; omega
    have q : 0<Mirror.step y := by unfold Mirror.step; split <;> omega
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have f : step z + Mirror.step y = 2^i*(3^(y%2)*k) := by
      rw [Nat.mul_left_comm (2^i)]
      unfold step
      split
      · rw [show y%2=0 by omega] at e ⊢; omega
      rw [show y%2=1 by omega] at e ⊢; omega
    rw [run,Mirror.run,Mirror.odds,Nat.pow_add,Nat.mul_comm (3^(y%2)),
      Nat.mul_assoc]
    exact ih _ _ f q

theorem shadow {x k t : Nat} (h : x+5=2^t*k) :
    run x t + Mirror.run 5 t = 3^Mirror.odds 5 t*k := by
  exact complement_run h (by decide)

theorem terminal {z i : Nat} (l : 0<odds z i) : run z i%3≠0 := by
  induction i generalizing z with
  | zero => contradiction
  | succ i ih =>
    rw [odds] at l
    rw [run]
    by_cases g : 0<odds (step z) i
    · exact ih g
    apply avoid_three
    unfold step; split <;> omega

/-- An extra time step is useless if the base start is a multiple of
three. The suffix consuming the original odd budget must take at
least the original time. Equality would have to merge at the start. -/
theorem one_more {x z s t k : Nat} (hx : x+5=2^t*k)
    (div : x%3=0) (big : 22≤k)
    (l : s≤t+1) (hit : run z s=run x t) : x≤z := by
  have h := shadow hx
  rw [← hit] at h
  by_cases a : odds z s≤Mirror.odds 5 t
  · rcases Nat.le_total s t with u|u
    · have := deadline u h; omega
    by_cases p : s=t
    · have := deadline (Nat.le_of_eq p) h; omega
    have := longer (by omega : t<s) big h a
    omega
  obtain ⟨i,u,v⟩ := suffix (Nat.le_of_not_ge a)
  have f : run (run z i) (s-i)+Mirror.run 5 t=3^Mirror.odds 5 t*k := by
    rw [← run_add,Nat.add_sub_of_le u,h]
  have pi : 0<i := by
    by_cases p : i=0
    · rw [p,run,Nat.sub_zero] at v; omega
    omega
  obtain ⟨p,q⟩ := short (by omega : s-i≤t) f (Nat.le_of_eq v)
  have d := q v
  have eq : run z i=x := by
    obtain ⟨y,e,c,g⟩ := partner (d:=0) f (by omega)
    have := floor5 e
    rw [d,Nat.pow_zero,Nat.one_mul] at g
    omega
  have g : 0<odds z i := by
    have e := odds_add z i (s-i)
    rw [Nat.add_sub_of_le u,v] at e; omega
  exact False.elim (terminal g (by rw [eq,div]))

theorem immune (T B : Nat) :
    ∃ x>B, x%3=0 ∧ ∀ t≤T, ∀ z<x, ∀ s,
      run z s=run x t → t+1<s ∧ Mirror.odds 5 t < odds z s := by
  let k := 2^T*(3*B+26)
  let x := 2^T*k-5
  have large := Nat.le_mul_of_pos_left (3*B+26) (show 0<2^T from Nat.pow_pos (by decide))
  have g : k≥3*B+26 := large
  have a := Nat.le_mul_of_pos_left k (show 0<2^T from Nat.pow_pos (by decide))
  have e : x+5=2^T*k := by unfold x; omega
  have div : x%3=0 := by
    have := Progressions.pow_unit T
    unfold k at e
    have h := congrArg (·%3) e
    rw [Nat.mul_mod (2^T),Nat.mul_mod (2^T)] at h
    rcases (show 2^T%3=1 ∨ 2^T%3=2 by omega) with p|p <;> rw [p] at h <;> omega
  refine ⟨x,by omega,div,fun t l z small s hit => ?_⟩
  let q := 2^(T-t)*k
  have f : x+5=2^t*q := by
    unfold q; rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l,e]
  have u : 22≤q := Nat.le_trans (by omega : 22≤k)
    (Nat.le_mul_of_pos_left k (Nat.pow_pos (by decide)))
  have d : t+1<s := Nat.lt_of_not_ge (fun v => Nat.not_le_of_lt small
    (one_more f div u v hit))
  refine ⟨d,Nat.lt_of_not_ge (fun v => ?_)⟩
  have y := shadow f
  rw [← hit] at y
  have := longer (by omega : t<s) u y v
  omega

end Collatz.Maximal
