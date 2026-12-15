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

end Collatz.Factors
