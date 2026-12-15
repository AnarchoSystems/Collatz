/-
# Selection by the first run in a binary window

The initial run counts consecutive ones until a zero or the end of the
window. A selected window starts with a one and its initial run is at
least as long as every run visible later in the window.
-/

namespace Collatz.Polymaps.RunEntry

def run (s : Nat → Bool) (i h : Nat) : Nat :=
  Nat.repeat (fun f j => ite (s j = true) (1 + f (j+1)) 0) h (fun _ => 0) i

theorem run_zero (s : Nat → Bool) (i : Nat) : run s i 0 = 0 := by rfl

theorem run_succ (s : Nat → Bool) (i h : Nat) :
    run s i (h+1) = ite (s i = true) (1 + run s (i+1) h) 0 := by rfl

def Selected (s : Nat → Bool) (i h : Nat) :=
  s i = true ∧ ∀ j : Fin h, run s (i + j.val) (h - j.val) ≤ run s i h

theorem run_pos {s : Nat → Bool} {i h : Nat} (hi : s i = true) (hh : 0 < h) :
    0 < run s i h := by
  induction h with
  | zero => omega
  | succ h =>
    rw [run_succ, ite_eq_left hi]
    omega

theorem run_le (s : Nat → Bool) (i h : Nat) : run s i h ≤ h := by
  induction h generalizing i with
  | zero => simp [run_zero]
  | succ h ih =>
    rw [run_succ]
    by_cases hi : s i = true
    · rw [ite_eq_left hi]
      have htail := ih (i + 1)
      omega
    · rw [ite_eq_right hi]
      omega

theorem run_mono {s : Nat → Bool} {i h h' : Nat} (hle : h ≤ h') :
    run s i h ≤ run s i h' := by
  induction h generalizing i h' with
  | zero => simp [run_zero]
  | succ h ih =>
    induction h' with
    | zero => omega
    | succ h' =>
      rw [run_succ, run_succ]
      by_cases hi : s i = true
      · simp only [ite_eq_left hi]
        exact Nat.add_le_add_left (ih (by omega)) 1
      · simp [hi]

/-- While the starting index stays inside the first run or at its first zero,
shifting it removes exactly that many ones from the truncated run. -/
theorem run_shift {s : Nat → Bool} {i h j : Nat} (hj : j ≤ run s i h) :
    run s (i + j) (h - j) = run s i h - j := by
  induction j generalizing i h with
  | zero => simp
  | succ j ih =>
    induction h with
    | zero => simp [run_zero] at hj
    | succ h =>
      have hi : s i = true := by
        by_cases hi : s i = true
        · exact hi
        · simp [run_succ, hi] at hj
      simp only [run_succ, ite_eq_left hi] at hj
      rw [show i + (j + 1) = i + 1 + j by omega,
        show h + 1 - (j + 1) = h - j by omega, ih (by omega), run_succ, ite_eq_left hi]
      omega

private theorem true_of_run_pos {s : Nat → Bool} {i h : Nat} (hpos : 0 < run s i h) :
    s i = true := by
  induction h with
  | zero => simp [run_zero] at hpos
  | succ h =>
    by_cases hi : s i = true
    · exact hi
    · simp [run_succ, hi] at hpos

theorem progress {s : Nat → Bool} {i h : Nat} (hi : s i = true) (hh : 3 ≤ h)
    (hf : ¬ Selected s i h) :
    run s i h ≤ (h - 2) / 2 ∧
      ∃ j, 0 < j ∧ j ≤ h - run s i h - 1 ∧ s (i + j) = true ∧ run s i h < run s (i + j) h := by
  have hw : ∃ j : Fin h, run s i h < run s (i + j.val) (h - j.val) := by
    refine Classical.byContradiction fun hnone => hf ⟨hi, fun j => ?_⟩
    exact Nat.le_of_not_gt fun hlt => hnone ⟨j, hlt⟩
  obtain ⟨j, hj⟩ := hw
  have hafter : run s i h < j.val := by
    apply Nat.lt_of_not_ge
    intro hle
    rw [run_shift hle] at hj
    omega
  have hcap := run_le s (i + j.val) (h - j.val)
  have hbit := true_of_run_pos (by omega : 0 < run s (i + j.val) (h - j.val))
  have hlonger := Nat.lt_of_lt_of_le hj (run_mono (Nat.sub_le h j.val))
  exact ⟨by omega, j.val, by omega, by omega, hbit, hlonger⟩


/- Each failed length k is charged at most h−k−1 once. -/

def cost (h k : Nat) : Nat :=
  k.fold (fun i _ acc => acc + (h - (i+1) - 1)) 0

theorem cost_succ (h k : Nat) : cost h (k+1) = cost h k + (h - (k+1) - 1) := by
  unfold cost
  rw [Nat.fold_succ]

theorem cost_zero (h : Nat) : cost h 0 = 0 := by rfl

theorem cost_formula (h q : Nat) (hq : q+1 ≤ h) :
    cost h q = q * (h-1) - q * (q+1) / 2 := by
  have he : cost h q + q * (q+1) / 2 = q * (h-1) := by
    induction q with
    | zero => simp [cost_zero]
    | succ q ih =>
      have hi := ih (by omega)
      rw [cost_succ, Nat.succ_mul _ (h-1), Nat.succ_mul q (q+1+1), Nat.mul_succ q (q+1)]
      omega
  omega

def bound (h : Nat) : Nat :=
  ((h-2)/2) * (h-1) - ((h-2)/2) * ((h-2)/2+1) / 2

private theorem search {s : Nat → Bool} {h : Nat} (hh : 3 ≤ h)
    (fuel i k : Nat) (hi : s i = true) (hk : k+1 ≤ run s i h)
    (hbudget : k + fuel = (h-2)/2) :
    ∃ r, i ≤ r ∧ r + cost h k ≤ i + cost h ((h-2)/2) ∧ Selected s r h := by
  induction fuel generalizing i k with
  | zero =>
    have he : k = (h-2)/2 := by omega
    refine ⟨i, Nat.le_refl _, by simp [he], ?_⟩
    apply Classical.byContradiction
    intro hf
    have hu := (progress hi hh hf).1
    omega
  | succ fuel ih =>
    by_cases hs : Selected s i h
    · have hmono : ∀ a b, a ≤ b → cost h a ≤ cost h b := by
        intro a b hab
        induction hab with
        | refl => exact Nat.le_refl _
        | step _ ht => rw [cost_succ]; omega
      have hm := hmono k ((h-2)/2) (by omega)
      exact ⟨i, Nat.le_refl _, by omega, hs⟩
    · obtain ⟨_, j, hj, hj', hs', hg⟩ := progress hi hh hs
      obtain ⟨r, hr, hc, hr'⟩ := ih (i+j) (k+1) hs' (by omega) (by omega)
      rw [cost_succ] at hc
      exact ⟨r, by omega, by omega, hr'⟩

theorem entry {s : Nat → Bool} {i h : Nat} (hi : s i = true) (hh : 3 ≤ h) :
    ∃ r, i ≤ r ∧ r ≤ i + bound h ∧ Selected s r h := by
  obtain ⟨r, hr, hc, hs⟩ := search hh ((h-2)/2) i 0 hi (run_pos hi (by omega)) (by omega)
  rw [cost_zero, Nat.add_zero, cost_formula h ((h-2)/2) (by omega)] at hc
  exact ⟨r, hr, hc, hs⟩

theorem from_zero {s : Nat → Bool} {h : Nat} (hs : s 0 = true) (hh : 3 ≤ h) :
    ∃ r, r ≤ bound h ∧ Selected s r h := by
  obtain ⟨r, _, hr, he⟩ := entry hs hh
  exact ⟨r, by omega, he⟩

/- Finite prefixes followed by zeros. The final run wins, all earlier ones lose. -/

def four (i : Nat) : Bool := decide (i = 0 ∨ i = 2 ∨ i = 3)

def sixteen (i : Nat) : Bool :=
  decide (i = 0 ∨ (14 ≤ i ∧ i ≤ 15) ∨ (27 ≤ i ∧ i ≤ 29) ∨
    (39 ≤ i ∧ i ≤ 42) ∨ (50 ≤ i ∧ i ≤ 54) ∨ (60 ≤ i ∧ i ≤ 65) ∨
    (69 ≤ i ∧ i ≤ 75) ∨ (77 ≤ i ∧ i ≤ 84))

theorem first_four :
    four 0 = true ∧ bound 4 = 2 ∧ Selected four 2 4 ∧
      ∀ j : Fin 2, ¬ Selected four j.val 4 := by
  unfold Selected
  decide

theorem first_sixteen :
    sixteen 0 = true ∧ bound 16 = 77 ∧ Selected sixteen 77 16 ∧
      ∀ j : Fin 77, ¬ Selected sixteen j.val 16 := by
  unfold Selected
  decide

end Collatz.Polymaps.RunEntry
