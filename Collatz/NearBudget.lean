import Collatz.Scale

namespace Collatz.NearBudget
open Family

theorem actual (x t : Nat) :
    ∃ w, trace 1 x w (run x t) ∧ w.length=t ∧ count w=odds x t := by
  induction t generalizing x with
  | zero => exact ⟨[],rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨w,h,l,c⟩ := ih (step x)
    have bit : (decide (x%2=1)).toNat=x%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e]
    exact ⟨decide (x%2=1)::w,⟨bit.symm,h⟩,by simp [l],by rw [count,bit,c,odds]⟩

theorem one (x i : Nat) : runB 1 x i = run x i := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih _

/-- If every point including the endpoint stays above m, even a
downward displacement can absorb only a limited power gap. -/
theorem budget (x t m : Nat) (px : 0<x) (floor : ∀ i≤t, m≤run x i) :
    3*m*2^t ≤ 3*m*3^odds x t + (odds x t+3*(x-run x t))*2^t := by
  obtain ⟨w,h,l,c⟩ := actual x t
  have a := affine_trace (b:=1) rfl w h
  have z := Capacity.charge (m:=m) rfl w h (by
    intro i p; rw [one]; exact floor i (by omega))
  rw [l,c,Nat.one_mul] at a
  rw [l,c] at z
  let y := run x t
  have diff : x ≤ y+(x-y) := by omega
  have d : 3*m*3^odds x t*(x-y) ≤ 3*y*2^t*(x-y) ∨ 2^t≤3^odds x t := by
    rcases Nat.le_total (2^t) (3^odds x t) with g|g
    · exact Or.inr g
    exact Or.inl (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 3
      (floor t (Nat.le_refl _))) g))
  rcases d with d|d
  · apply Nat.le_of_mul_le_mul_right _ (run_pos x t px)
    rw [Nat.mul_assoc (3*m) (2^t),a,Nat.mul_add,Nat.add_mul _ _ (run x t),
      Nat.add_mul (odds x t),Nat.add_mul _ _ (run x t),Nat.mul_assoc (odds x t)]
    have k := Nat.mul_le_mul_left (3*m*3^odds x t) diff
    rw [Nat.mul_add] at k
    rw [← Nat.mul_assoc (3*m)]
    rw [show 3*y*2^t*(x-y)=3*(x-y)*2^t*y by ac_rfl] at d
    unfold y at *
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ d) (Nat.le_add_right ..)

/-- Expanding segments necessarily move upward at least as far as
their multiplicative part predicts. -/
theorem expanding (x t : Nat) :
    3^odds x t * x ≤ 2^t * (x+(run x t-x)) := by
  obtain ⟨w,h,l,c⟩ := actual x t
  have a := affine_trace (b:=1) rfl w h
  rw [l,c] at a
  exact Nat.le_trans (by omega : 3^odds x t*x ≤ 2^t*run x t)
    (Nat.mul_le_mul_left _ (by omega))

/-- A witness works in both directions. The contracting test charges
only a drop, while the expanding test charges only a rise. -/
def Witness (x t m : Nat) : Prop :=
  3*m*3^odds x t + (odds x t + 3*(x-run x t))*2^t < 3*m*2^t ∨
  2^t*(m+(run x t-x)) < 3^odds x t*m

theorem hit {x t m : Nat} (px : 0<x) (w : Witness x t m) :
    ∃ i≤t, run x i < m := by
  apply Classical.byContradiction
  intro no
  have floor (i : Nat) (l : i≤t) : m≤run x i :=
    Nat.le_of_not_gt (fun e => no ⟨i,l,e⟩)
  rcases w with h|h
  · exact Nat.not_lt_of_ge (budget x t m px floor) h
  have f : m ≤ x := floor 0 (Nat.zero_le _)
  have e := expanding x t
  rw [Nat.mul_add] at e h
  have g : 2^t ≤ 3^odds x t := by
    apply Nat.le_of_not_gt; intro l
    have := Nat.mul_le_mul_right m (Nat.le_of_lt l); omega
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le f
  have := Nat.mul_le_mul_right d g
  rw [r,Nat.mul_add,Nat.mul_add (2^t) m] at e
  rw [r] at h this
  omega

theorem visits (xs : List Nat) (k T : Nat) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ ∃ i<T, run x i < 2^k) :
    xs.length * 101^k ≤ T * (3 * 200^k) := by
  induction T generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨i,p,_⟩ := (ok x (by simp)).2
      omega
  | succ T ih =>
    let p := fun x => decide (run x T < 2^k)
    let q := fun x => !p x
    let ys := (xs.filter p).map (fun x => run x T)
    have free : Free ys := by
      intro i
      unfold ys
      rw [List.map_map]
      simpa only [Function.comp_def,run_add] using (f.filter p) (T+i)
    have a := visit_bound ys k free (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      obtain ⟨hx,h⟩ := List.mem_filter.mp hx
      exact ⟨fun i => by rw [← run_add]; exact (ok x hx).1 _,of_decide_eq_true h⟩)
    unfold ys at a
    rw [List.length_map] at a
    have b := ih (xs.filter q) (f.filter q) (by
      intro x hx
      obtain ⟨m,h⟩ := List.mem_filter.mp hx
      obtain ⟨hi,i,l,r⟩ := ok x m
      simp only [q,p,Bool.not_eq_true',decide_eq_false_iff_not] at h
      exact ⟨hi,i,by cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
        | inl e => subst i; contradiction
        | inr e => exact e,r⟩)
    rw [split_length xs p,Nat.add_mul,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add b a

/-- All durations and displacements together, with no factor
depending on the number of possible displacements. -/
theorem joint (xs : List Nat) (k T : Nat) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ ∃ t≤T, Witness x t (2^k)) :
    xs.length * 101^k ≤ (T+1) * (3 * 200^k) := by
  apply visits xs k _ f
  intro x hx
  obtain ⟨hi,t,l,w⟩ := ok x hx
  have p : 8≤x := hi 0
  obtain ⟨i,r,h⟩ := hit (by omega : 0<x) w
  exact ⟨hi,i,by omega,h⟩


/-- If all starts eventually arrive at one target, each time slot
can pay for at most one start under the no-common-time-merger premise. -/
theorem depth_cap (xs : List Nat) (m T : Nat) (f : Free xs)
    (reach : ∀ x ∈ xs, ∃ t<T, run x t=m) : xs.length ≤ T := by
  induction T generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs =>
      obtain ⟨i,l,_⟩ := reach x (by simp)
      omega
  | succ T ih =>
    let p := fun x => decide (run x T=m)
    let q := fun x => !p x
    have a : ((xs.filter p).map (fun x => run x T)).length ≤ [m].length := by
      apply ((f.filter p) T).length_le_of_subset
      intro y h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
    rw [List.length_map] at a
    have b := ih (xs.filter q) (f.filter q) (by
      intro x hx
      obtain ⟨m',h⟩ := List.mem_filter.mp hx
      obtain ⟨i,l,r⟩ := reach x m'
      simp only [q,p,Bool.not_eq_true',decide_eq_false_iff_not] at h
      have : i≠T := fun e => h (e ▸ r)
      exact ⟨i,by omega,r⟩)
    rw [split_length xs p,Nat.add_comm]
    exact Nat.add_le_add b a

/-- On one escaping trajectory the count applies to any selection
of distinct observation times, with no bound on where they occur. -/
theorem escape {n : Nat} (esc : Escapes n) (times : List Nat) (nd : times.Nodup)
    (k T : Nat) (ok : ∀ i ∈ times, ∃ t≤T, Witness (run n i) t (2^k)) :
    times.length * 101^k ≤ (T+1)*(3*200^k) := by
  let xs := times.map (run n)
  have f : Free xs := by
    intro j
    unfold xs
    rw [List.map_map]
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro i l ne
    simp only [Function.comp_def,← run_add]
    rcases Nat.lt_or_gt_of_ne ne with a|a
    · exact esc _ _ (by omega)
    exact Ne.symm (esc _ _ (by omega))
  have a := joint xs k T f (by
    intro x h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact ⟨(esc.tail i).high, ok i m⟩)
  simpa [xs] using a

end Collatz.NearBudget
