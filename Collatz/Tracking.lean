import Collatz.Level

namespace Collatz.Range

/-- Two histories stay within a factor three, including both endpoints. -/
def Track (x y t : Nat) := ∀ i≤t, run x i≤3*run y i ∧ run y i≤3*run x i

def tally (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => tally x t + odds x (t+1)

variable {x y t : Nat}

theorem Track.symm (h : Track x y t) : Track y x t :=
  fun i l => (h i l).symm

theorem Track.prev (h : Track x y (t+1)) : Track x y t :=
  fun i l => h i (by omega)

theorem Track.order (h : Track x y t) (l : x≤y) :
    (run x t≤run y t ∧ odds x t=odds y t) ∨
    (run y t<run x t ∧ odds x t=odds y t+1) := by
  induction t with
  | zero => exact Or.inl ⟨l,rfl⟩
  | succ t ih =>
    have v := ih h.prev
    have a := h t (by omega)
    have b := h (t+1) (by omega)
    rw [run_add,run_add] at b
    rw [run_add,run_add,odds_add,odds_add]
    simp only [run,odds,Nat.add_zero] at b ⊢
    rcases Nat.mod_two_eq_zero_or_one (run x t) with e|e <;>
      rcases Nat.mod_two_eq_zero_or_one (run y t) with f|f
    · have := even e; have := even f; omega
    · have := even e; have := odd f; omega
    · have := odd e; have := even f; omega
    have := odd e; have := odd f; omega

theorem Track.bounds (h : Track x y t) (l : x≤y) :
    tally y t≤tally x t ∧ tally x t≤tally y t+t := by
  induction t with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ t ih =>
    have := ih h.prev
    have := h.order l
    rw [tally,tally]
    omega

theorem Track.word (h : Track x y t) (l : x≤y) (e : tally x t=tally y t) :
    Factors.block x t=Factors.block y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tally,tally] at e
    have := h.prev.bounds l
    have := h.order l
    have g := h.prev.order l
    have p : odds x (t+1)=odds y (t+1) := by omega
    have u : tally x t=tally y t := by omega
    have d := ih h.prev u
    have a : odds x t=odds y t := by
      cases t with
      | zero => rfl
      | succ t =>
        rw [tally,tally] at u
        have := h.prev.prev.bounds l
        omega
    rw [odds_add,odds_add,a] at p
    have b := Nat.add_left_cancel p
    simp only [odds,Nat.add_zero] at b
    exact join (b:=1) d (by simp [Factors.block,b])

def tallyResidue (x t : Nat) := tally x t % (t+1)

theorem Track.parity (h : Track x y t) (e : tallyResidue x t=tallyResidue y t) :
    Factors.block x t=Factors.block y t := by
  have a {u v : Nat} (f : Track u v t) (l : u≤v) (z : tallyResidue u t=tallyResidue v t) :
      Factors.block u t=Factors.block v t := by
    apply f.word l
    obtain ⟨b,c⟩ := f.bounds l
    unfold tallyResidue at z
    have j := Nat.mod_add_div (tally u t) (t+1)
    have r := Nat.mod_add_div (tally v t) (t+1)
    rw [z] at j
    by_cases q : tally u t / (t+1) ≤ tally v t / (t+1)
    · have := Nat.mul_le_mul_left (t+1) q; omega
    have d := Nat.mul_le_mul_left (t+1) (Nat.lt_of_not_ge q)
    rw [Nat.mul_succ] at d
    omega
  rcases Nat.le_total x y with l|l
  · exact a h l e
  exact (a h.symm l e.symm).symm


/-- k+2 distinct starts that fit in a common interval of width less than
2^k cannot remain within a factor three of one another for k steps. -/
theorem separation (k : Nat) (f : Nat → Nat)
    (sep : ∀ i j, i<j → j≤k+1 → f i≠f j)
    (width : ∀ i j, i≤k+1 → j≤k+1 → f i<f j+2^k) :
    ∃ i j, i<j ∧ j≤k+1 ∧ ¬Track (f i) (f j) k := by
  obtain ⟨i,j,l,b,e⟩ := pigeon k (fun i => tallyResidue (f i) k)
    (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  refine ⟨i,j,l,b,fun h => ?_⟩
  have d := h.parity e
  rcases Nat.lt_or_gt_of_ne (sep i j l b) with a|a
  · have := Nat.le_of_dvd (by omega : 0<f j-f i) (Factors.divides (Nat.le_of_lt a) d)
    have := width j i b (by omega)
    omega
  have := Nat.le_of_dvd (by omega : 0<f i-f j) (Factors.divides (Nat.le_of_lt a) d.symm)
  have := width i j (by omega) b
  omega

theorem short_stay {k m : Nat} (width : 2*m<2^k)
    (fresh : Fresh x (k+2))
    (inside : ∀ i≤2*k+1, m≤run x i ∧ run x i≤3*m) : False := by
  obtain ⟨i,j,l,b,h⟩ := separation k (run x) (fun i j a u => fresh i j a (by omega)) (by
    intro i j a u
    have := inside i (by omega)
    have := inside j (by omega)
    omega)
  apply h
  intro s v
  rw [← run_add,← run_add]
  have := inside (i+s) (by omega)
  have := inside (j+s) (by omega)
  omega

/-- If the width is relaxed, a first discrepancy in the other direction
is possible. The ratio tends to three as d increases. -/
theorem sharp (d : Nat) :
    odds (2*d) 1 < odds (2*d+1) 1 ∧ run (2*d+1) 1=3*run (2*d) 1+2 := by
  simp only [odds,run]
  unfold step; split <;> split <;> omega

end Collatz.Range
