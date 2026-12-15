import Collatz.Core

/-!
The maximizing prefix used in updates/last-tilt.md. The integers
6309 and 10000 keep the time penalty independent of real logarithms.
-/
namespace Collatz.LastTilt

def score (x t : Nat) : Int :=
  6309 * (t : Int) - 10000 * (odds x t : Int)

def Record (x t : Nat) : Prop :=
  ∀ j ≤ t, score x j ≤ score x t

theorem suffix (x t j : Nat) :
    score x (t+j) = score x t + score (run x t) j := by
  unfold score
  rw [odds_add]
  omega

theorem maximum (x v h : Nat) (hv : Record x v) :
    ∃ t, v ≤ t ∧ t ≤ v+h ∧ ∀ j ≤ v+h, score x j ≤ score x t := by
  induction h with
  | zero => exact ⟨v, by omega, by omega, hv⟩
  | succ h ih =>
    obtain ⟨t, hvt, ht, hm⟩ := ih
    by_cases hnew : score x t ≤ score x (v+h.succ)
    · refine ⟨v+h.succ, by omega, Nat.le_refl _, ?_⟩
      intro j hj
      by_cases last : j = v+h.succ
      · rw [last]; exact Int.le_refl _
      · exact Int.le_trans (hm j (by omega)) hnew
    · refine ⟨t, hvt, by omega, ?_⟩
      intro j hj
      by_cases last : j = v+h.succ
      · rw [last]; omega
      · exact hm j (by omega)

/-- Every suffix ending at a record contracts even with the odd
log multiplier rounded up to 158497/100000 before division by two. -/
theorem contracts {x t : Nat} (ht : Record x t) (j : Nat) (hj : j ≤ t) :
    158497 * (odds x t - odds x j) + 4 * (t-j) ≤ 100000 * (t-j) := by
  have h := ht j hj
  unfold score at h
  omega

/-- Starting at a record, either a later record gains at least k bits
of multiplier drop, or a full length-h high-count word is available. -/
theorem dropOrDense (x v k h : Nat) (hv : Record x v) :
    ∃ t, v ≤ t ∧ t ≤ v+25000*k+h ∧ Record x t ∧
      (158497 * (odds x t - odds x v) + 100000*k ≤ 100000*(t-v) ∨
       (t < v+25000*k ∧
        ∀ j ≤ h, 6309*j ≤ 10000 * odds (run x t) j)) := by
  obtain ⟨t, hvt, ht, hm⟩ := maximum x v (25000*k+h) hv
  have hr : Record x t := fun j hj => hm j (Nat.le_trans hj ht)
  refine ⟨t, hvt, by omega, hr, ?_⟩
  by_cases late : v+25000*k ≤ t
  · have := contracts hr v hvt
    left; omega
  · right
    refine ⟨by omega, ?_⟩
    intro j hj
    have H := hm (t+j) (by omega)
    rw [suffix] at H
    unfold score at H
    omega

end Collatz.LastTilt
