import Collatz.Core

/-! Compare two paths to a common vertex by their odd counts and
shortcut lengths. All inequalities are cross-multiplied. -/
namespace Collatz.GainRay

def Better (x i y j : Nat) : Prop :=
  3 ^ odds y j * 2 ^ i < 3 ^ odds x i * 2 ^ j

/-- x has a path of strictly greater gain into the orbit from y. -/
def Beats (x y : Nat) : Prop :=
  ∃ i j, run x i = run y j ∧ Better x i y j

def Optimal (y : Nat) : Prop := ∀ x, 0 < x → ¬ Beats x y

/-- A common upper bound on the height divided by the gain of each prefix. -/
def Bounded (y B : Nat) : Prop :=
  ∀ j, 2 ^ j * run y j ≤ 3 ^ odds y j * B

theorem extend {x i y j : Nat} (meet : run x i = run y j)
    (h : Better x i y j) (k : Nat) : Better x (i+k) y (j+k) := by
  unfold Better at *
  rw [odds_add, odds_add, meet, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
  have pos : 0 < 3 ^ odds (run y j) k * 2 ^ k :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    _ = (3 ^ odds y j * 2 ^ i) * (3 ^ odds (run y j) k * 2 ^ k) := by ac_rfl
    _ < (3 ^ odds x i * 2 ^ j) * (3 ^ odds (run y j) k * 2 ^ k) :=
      Nat.mul_lt_mul_of_pos_right h pos
    _ = _ := by ac_rfl

theorem chain {x i y j z k : Nat} (a : Better x i y j) (b : Better y j z k) :
    Better x i z k := by
  unfold Better at *
  apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ odds y j * 2 ^ j)
  calc
    _ = (3 ^ odds y j * 2 ^ i) * (3 ^ odds z k * 2 ^ j) := by ac_rfl
    _ < (3 ^ odds x i * 2 ^ j) * (3 ^ odds y j * 2 ^ k) :=
      Nat.mul_lt_mul_of_lt_of_lt a b
    _ = _ := by ac_rfl

theorem trans {x y z : Nat} (a : Beats x y) (b : Beats y z) : Beats x z := by
  obtain ⟨i,j,e,h⟩ := a
  obtain ⟨k,l,f,g⟩ := b
  have v := extend f g j
  rw [Nat.add_comm k j] at v
  exact ⟨i+k,l+j,by rw [run_add, run_add z, e, ← f, ← run_add, Nat.add_comm j, run_add],
    chain (extend e h k) v⟩

theorem below {x y B : Nat} (hx : 0 < x) (h : Bounded y B) (a : Beats x y) : x < B := by
  obtain ⟨i,j,e,g⟩ := a
  obtain ⟨c,f,_⟩ := cycle_eq x i
  rw [e] at f
  unfold Better at g
  apply Nat.lt_of_mul_lt_mul_left (a := 3 ^ odds y j * 2 ^ i)
  calc
    _ < 3 ^ odds x i * 2 ^ j * x := Nat.mul_lt_mul_of_pos_right g (by omega)
    _ = 2 ^ j * (3 ^ odds x i * x) := by ac_rfl
    _ ≤ 2 ^ j * (2 ^ i * run y j) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ i * (2 ^ j * run y j) := by ac_rfl
    _ ≤ 2 ^ i * (3 ^ odds y j * B) := Nat.mul_le_mul_left _ (h j)
    _ = _ := by ac_rfl

def Distinct (x : Nat) : Prop := ∀ i j, run x i = run x j → i = j

theorem transfer {x y : Nat} (h : Distinct y) (a : Beats x y) : Distinct x := by
  obtain ⟨i,j,e,_⟩ := a
  intro u v same
  have f : run y (j+u) = run y (j+v) := by
    rw [run_add, run_add y, ← e, ← run_add, ← run_add, Nat.add_comm i u,
      Nat.add_comm i v, run_add, run_add x, same]
  exact Nat.add_left_cancel (h _ _ f)

theorem no_self {x : Nat} (h : Distinct x) : ¬ Beats x x := by
  rintro ⟨i,j,e,g⟩
  rw [h _ _ e] at g
  exact Nat.lt_irrefl _ g

theorem select (xs : List Nat) (y : Nat) (hy : 0 < y) (d : Distinct y) :
    ∃ z, 0 < z ∧ (z = y ∨ Beats z y) ∧ ∀ x ∈ xs, 0 < x → ¬ Beats x z := by
  induction xs generalizing y with
  | nil => exact ⟨y,hy,.inl rfl,by simp⟩
  | cons a xs ih =>
    by_cases h : 0 < a ∧ Beats a y
    · obtain ⟨z,hz,e,f⟩ := ih a h.1 (transfer d h.2)
      have g : Beats z y := e.elim (fun t => t.symm ▸ h.2) (fun t => trans t h.2)
      refine ⟨z,hz,.inr g,?_⟩
      intro x hx px b
      rcases List.mem_cons.mp hx with rfl | m
      · apply no_self (transfer d h.2)
        rcases e with rfl | t
        · exact b
        · exact trans b t
      · exact f x m px b
    · obtain ⟨z,hz,e,f⟩ := ih y hy d
      refine ⟨z,hz,e,?_⟩
      intro x hx px b
      rcases List.mem_cons.mp hx with rfl | m
      · apply h
        refine ⟨px,?_⟩
        rcases e with rfl | t
        · exact b
        · exact trans b t
      · exact f x m px b

theorem exists_optimal {y B : Nat} (hy : 0 < y) (d : Distinct y) (bound : Bounded y B) :
    ∃ z, 0 < z ∧ (z = y ∨ Beats z y) ∧ Optimal z := by
  obtain ⟨z,hz,e,f⟩ := select (List.range B) y hy d
  refine ⟨z,hz,e,?_⟩
  intro x hx a
  apply f x _ hx a
  apply List.mem_range.mpr
  apply below hx bound
  rcases e with rfl | t
  · exact a
  · exact trans a t

theorem optimal_distinct {x : Nat} (hx : 0 < x) (h : Optimal x) : Distinct x := by
  suffices strict : ∀ i j, i < j → run x i ≠ run x j by
    intro i j e
    by_cases a : i < j
    · exact False.elim (strict i j a e)
    by_cases b : j < i
    · exact False.elim (strict j i b e.symm)
    omega
  intro i j l e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have f := cycle_ratio _ k (run_pos x i hx) (by omega) (by rw [← run_add, e.symm])
  apply h x hx
  refine ⟨i,i+k,e,?_⟩
  unfold Better
  rw [odds_add,Nat.pow_add,Nat.pow_add, Nat.mul_right_comm]
  rw [← Nat.mul_assoc (3 ^ odds x i) (2 ^ i)]
  exact Nat.mul_lt_mul_of_pos_left f (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- A competitor with no steps forces every prefix to have gain at least one. -/
theorem prefix_gain {x : Nat} (hx : 0 < x) (h : Optimal x) (j : Nat) :
    2^j ≤ 3^odds x j := by
  apply Nat.le_of_not_gt
  intro b
  apply h (run x j) (run_pos x j hx)
  exact ⟨0,j,rfl,by simpa [Better, odds] using b⟩

/-- Two optimal rays meeting anywhere have the same gain there. -/
theorem tie {x y i j : Nat} (hx : 0 < x) (hy : 0 < y)
    (a : Optimal x) (b : Optimal y) (e : run x i = run y j) :
    3 ^ odds y j * 2 ^ i = 3 ^ odds x i * 2 ^ j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun t => a y hy ⟨j,i,e.symm,t⟩)
  · exact Nat.le_of_not_gt (fun t => b x hx ⟨i,j,e,t⟩)

/-- Every distinct positive orbit with bounded normalized height meets
an optimal orbit, whose starting value is at most the given bound. -/
theorem ray {y B : Nat} (hy : 0 < y) (d : Distinct y) (bound : Bounded y B) :
    ∃ z, 0 < z ∧ z ≤ B ∧ Optimal z ∧ ∃ i j, run z i = run y j := by
  obtain ⟨z,hz,e,h⟩ := exists_optimal hy d bound
  refine ⟨z,hz,?_,h,?_⟩
  · rcases e with rfl | t
    · simpa [odds,run] using bound 0
    · exact Nat.le_of_lt (below hz bound t)
  · rcases e with rfl | ⟨i,j,t,_⟩
    · exact ⟨0,0,rfl⟩
    · exact ⟨i,j,t⟩

end Collatz.GainRay
