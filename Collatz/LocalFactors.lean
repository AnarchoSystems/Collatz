import Collatz.Factors

namespace Collatz.Factors

/-- At least m different length-k words with starting dates strictly below N. -/
def ManyBefore (x k m N : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → f i < N) ∧
    ∀ i j, i < j → j < m → block (run x (f i)) k ≠ block (run x (f j)) k

theorem shift_before {x k m N s W : Nat} (time : s + W ≤ N)
    (many : ManyBefore (run x s) k m W) : ManyBefore x k m N := by
  obtain ⟨f, bound, diff⟩ := many
  refine ⟨fun i => s + f i, fun i hi => ?_, fun i j h l => ?_⟩
  · have := bound i hi
    dsimp
    omega
  · simp only [run_add]
    exact diff i j h l

/-- Each return below 2^h buys h consecutive dates below 2^(h+h). -/
theorem low_dates {x h W N : Nat}
    (returns : ∀ s, s + W ≤ N → run x s < 2^(h+h) →
      ∃ t, s ≤ t ∧ t ≤ s + W ∧ run x t < 2^h)
    (j : Nat) (time : j * (W+h) ≤ N) (start : x < 2^(h+h)) :
    ∃ endTime, endTime ≤ j * (W+h) ∧ run x endTime < 2^(h+h) ∧
      ∃ f : Nat → Nat, (∀ i, i < j*h → f i < endTime ∧ run x (f i) < 2^(h+h)) ∧
        ∀ i l, i < l → l < j*h → f i < f l := by
  induction j with
  | zero =>
    exact ⟨0, Nat.zero_le _, start, fun _ => 0, by simp, by simp⟩
  | succ j ih =>
    rw [Nat.succ_mul] at time
    obtain ⟨s, hs, small, f, bound, inc⟩ := ih (by omega)
    obtain ⟨t, st, ts, ht⟩ := returns s (by omega) small
    have grow (i : Nat) (le : i ≤ h) : run x (t+i) < 2^(h+h) := by
      rw [run_add]
      apply ahead ht _ le
      rw [Nat.pow_add, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) h
    rw [Nat.succ_mul, Nat.succ_mul]
    refine ⟨t+h, by omega, grow h (Nat.le_refl _),
      fun i => if i < j*h then f i else t + (i-j*h), ?_, ?_⟩
    · intro i hi
      dsimp
      split
      · next l =>
          obtain ⟨a,b⟩ := bound i l
          exact ⟨by omega,b⟩
      · exact ⟨by omega, grow _ (by omega)⟩
    · intro i l il hl
      dsimp
      split
      · next a =>
          have := (bound i a).1
          split
          · next b => exact inc i l il b
          · omega
      · split <;> omega

/-- Conditional finite transfer (PR #162, result 2). The arithmetic
high-interval input `high` stays an explicit hypothesis. It is open: a
finite-window factor bound for states kept above 2^h. If the states before
W + J(W+h) are distinct, either some window stays high, which gives the
factors directly, or the orbit keeps returning low, and `low_dates` with
`distinct` gives J·h distinguishable 2h-blocks. Pending verification. -/
theorem local_of_high {x h W J B : Nat}
    (size : h+h ≤ B) (start : x < 2^B)
    (high : ∀ y, 2^h ≤ y → y < 2^B →
      (∀ i, i ≤ W → 2^h ≤ run y i) → ManyBefore y (h+h) (J*h) W)
    (fresh : ∀ i j, i < j → j < W + J*(W+h) → run x i ≠ run x j) :
    ManyBefore x (h+h) (J*h) (W + J*(W+h)) := by
  apply Classical.byContradiction
  intro few
  let N := W + J*(W+h)
  have drop (s : Nat) (hs : s + W ≤ N) (small : run x s < 2^B) :
      ∃ t, s ≤ t ∧ t ≤ s + W ∧ run x t < 2^h := by
    apply Classical.byContradiction
    intro no
    have floorAt (i : Nat) (hi : i ≤ W) : 2^h ≤ run (run x s) i := by
      rw [← run_add]
      exact Nat.le_of_not_gt (fun z => no ⟨s+i, by omega, by omega, z⟩)
    exact few (shift_before hs (high _ (floorAt 0 (Nat.zero_le _)) small floorAt))
  obtain ⟨t, _, tw, low⟩ := drop 0 (by unfold N; omega) start
  have rets (s : Nat) (time : s+W ≤ J*(W+h)) (l : run (run x t) s < 2^(h+h)) :
      ∃ u, s ≤ u ∧ u ≤ s+W ∧ run (run x t) u < 2^h := by
    rw [← run_add] at l
    obtain ⟨v,a,b,c⟩ := drop (t+s) (by unfold N; omega)
      (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) size))
    exact ⟨v-t, by omega, by omega, by rw [← run_add, show t+(v-t)=v by omega]; exact c⟩
  obtain ⟨e, he, _, f, bound, inc⟩ := low_dates rets J (Nat.le_refl _)
    (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))
  apply few
  apply shift_before (s := t) (W := e) (by omega)
  refine ⟨f, fun i hi => (bound i hi).1, fun i j ij hj => ?_⟩
  apply distinct (bound i (by omega)).2 (bound j hj).2
  rw [← run_add, ← run_add]
  have := inc i j ij hj
  have := (bound j hj).1
  apply fresh <;> omega

end Collatz.Factors
