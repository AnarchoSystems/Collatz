import Collatz.Core

/-!
Switching the current source after one sampled parity.
See updates/coin-splice.md. The probability of a successful
switch is a separate analytic question.
-/
namespace Collatz.CoinSplice

/-- y i is the source after i replacements, c i the count of sampled
ones, and h i the delay after replacing the next bit. -/
structure Success (y c h : Nat → Nat) (s : Nat) : Prop where
  start : c 0 = 0
  bit : ∀ i < s, c i ≤ c (i+1) ∧ c (i+1) ≤ c i + 1
  state : ∀ i < s, run (y i) (h i + 1) = run (y (i+1)) (h i)
  count : ∀ i < s, c i + odds (y i) (h i + 1) =
    c (i+1) + odds (y (i+1)) (h i)

variable {y c h : Nat → Nat} {s : Nat}

/-- All completed switches preserve both the state and the cumulative
odd count, even when their delay intervals overlap. -/
theorem splice (ok : Success y c h s) (k j : Nat) (js : j ≤ s)
    (jk : j ≤ k) (done : ∀ i < j, i + 1 + h i ≤ k) :
    run (y 0) k = run (y j) (k-j) ∧
    odds (y 0) k = c j + odds (y j) (k-j) := by
  induction j with
  | zero => simp [ok.start]
  | succ j ih =>
    have dj := done j (by omega)
    obtain ⟨a,b⟩ := ih (by omega) (by omega) (fun i hi => done i (by omega))
    have state := ok.state j js
    have count := ok.count j js
    let r := k - (j + 1 + h j)
    have eq1 : k-j = (h j+1) + r := by omega
    have eq2 : k-(j+1) = h j + r := by omega
    rw [a,b,eq1,eq2,run_add _ _ r,run_add _ _ r,odds_add _ _ r,odds_add _ _ r,state]
    omega

/-- It suffices to complete the replacements before j. There is only
one error of size k-j, with no sum of earlier delays. -/
theorem track (ok : Success y c h s) (k j : Nat) (ks : k ≤ s)
    (jk : j ≤ k) (done : ∀ i < j, i + 1 + h i ≤ k) :
    odds (y 0) k ≤ c k + (k-j) ∧ c k ≤ odds (y 0) k + (k-j) := by
  have bounds : c j ≤ c k ∧ c k ≤ c j + (k-j) := by
    clear done
    induction k with
    | zero => have : j = 0 := by omega
              simp [this]
    | succ k ih =>
      by_cases last : j = k+1
      · simp [last]
      have := ih (by omega) (by omega)
      have := ok.bit k ks
      omega
  have eq := (splice ok k j (by omega) jk done).2
  have := odds_le (y j) (k-j)
  omega

end Collatz.CoinSplice
