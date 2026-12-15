import Collatz.Core

/-!
# A height cap for every window-threshold hypothesis

Many conditional results in this tree assume that the orbit is *high* where
they are applied: a window of `N` odd steps is constrained only once the
state there exceeds `4^N`, `9^N`, `2^(12N)` or `(36B·2^N)^2`. This file
records the unconditional inequalities that limit how high an orbit can get,
measured in odd steps, and the resulting cap on `N`.

* `envelope`: `2^(odds n t) * (run n t + 3) ≤ 3^(odds n t) * (n + 3)`.
  The shifted state `x+3` grows by a factor at most `3/2` per odd step and
  never grows at an even step. No positivity, cycle or growth hypothesis.
* `reach_cap`, `threshold_cap`: reaching height `H` costs odd steps. A
  threshold `H = C^N` with `C > 3/2` forces `(2C/3)^N ≤ n+3`, so the window
  length is capped logarithmically by the *entry* height.
* `cycle_min_cap`: on a nontrivial ordinary cycle the minimum `m` satisfies
  `m ≤ o * 4^(o-1)`, where `o` is the number of odd steps of the lap.
  Unconditional; the sharper `m ≤ t^16` of `Frequency.tall_min` assumes
  `Range.LogBound`.
* `cycle_height_cap`: combining the two, a state `N` odd steps past the
  minimum of a nontrivial cycle satisfies
  `2^N * (state + 3) ≤ 3^N * (o * 4^(o-1) + 3)`.

The envelope is sign blind: the same proof works for `(3x+b)/2` with the
shift `x+b` in place of `x+3`, so it holds verbatim for the `3x-1` mirror
and for `3x+5`. The minimum cap is not: it uses `3^o < 2^k` from
`cycle_ratio`, which fails for the mirror lap through 5, where `3^2 > 2^3`.
That is the step which distinguishes them.

Nothing here excludes a cycle or an escape. This is a screening tool: a
hypothesis asking for height `C^N` at a window of `N` odd steps can only be
used with `N ≤ log(entry height + 3) / log(2C/3)`.
-/

namespace Collatz.HeightCap

/-! ## The shifted growth envelope -/

/-- One shortcut step multiplies `x+3` by at most `3/2`, and only an odd step
can increase it. -/
theorem envelope_step (n : Nat) :
    2^(n % 2) * (step n + 3) ≤ 3^(n % 2) * (n + 3) := by
  by_cases h : n % 2 = 0
  · have e : step n = n / 2 := by unfold step; split <;> omega
    rw [h, e]
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  · have ho : n % 2 = 1 := by omega
    have s : 2 * step n = 3*n+1 := by unfold step; split <;> omega
    rw [ho]
    simp only [Nat.pow_one]
    omega

/-- **Growth envelope.** The shifted state grows by a factor at most `3/2`
per odd step, over any number of steps and from any start. -/
theorem envelope (n t : Nat) :
    2^(odds n t) * (run n t + 3) ≤ 3^(odds n t) * (n + 3) := by
  induction t generalizing n with
  | zero => simp [run, odds]
  | succ t ih =>
    have e := envelope_step n
    have i := ih (step n)
    rw [run, odds, Nat.pow_add, Nat.pow_add]
    calc 2^(n%2) * 2^(odds (step n) t) * (run (step n) t + 3)
        = 2^(n%2) * (2^(odds (step n) t) * (run (step n) t + 3)) := by
          rw [Nat.mul_assoc]
      _ ≤ 2^(n%2) * (3^(odds (step n) t) * (step n + 3)) :=
          Nat.mul_le_mul_left _ i
      _ = 3^(odds (step n) t) * (2^(n%2) * (step n + 3)) := by ac_rfl
      _ ≤ 3^(odds (step n) t) * (3^(n%2) * (n + 3)) := Nat.mul_le_mul_left _ e
      _ = 3^(n%2) * 3^(odds (step n) t) * (n + 3) := by ac_rfl

/-- **Height cap.** If the orbit reaches `H` within `t` steps, the odd steps
spent pay for it. -/
theorem reach_cap (n t H : Nat) (h : H ≤ run n t) :
    2^(odds n t) * (H + 3) ≤ 3^(odds n t) * (n + 3) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (envelope n t)

/-- A threshold of the form `C^N` at a window with `N = odds n t` odd steps
forces `(2C)^N ≤ 3^N * (n+3)`. For `C = 9` this reads `6^N ≤ n+3`. -/
theorem threshold_cap (n t C H : Nat) (hH : H ≤ run n t) (hC : C^(odds n t) ≤ H) :
    2^(odds n t) * C^(odds n t) ≤ 3^(odds n t) * (n + 3) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (reach_cap n t H hH)

/-! ## An unconditional cap for the minimum of a cycle -/

/-- `(m+1)^(o+1) ≤ m^(o+1) + (o+1) * (m+1)^o`: the crude binomial estimate. -/
theorem succ_pow_le (m o : Nat) :
    (m+1)^(o+1) ≤ m^(o+1) + (o+1) * (m+1)^o := by
  induction o with
  | zero => simp [Nat.pow_succ]
  | succ o ih =>
    have mono : m^(o+1) ≤ (m+1)^(o+1) := Nat.pow_le_pow_left (Nat.le_succ m) (o+1)
    have expand : (m^(o+1) + (o+1) * (m+1)^o) * (m+1)
        = m^(o+1) * m + m^(o+1) + (o+1) * (m+1)^(o+1) := by
      rw [Nat.add_mul, Nat.mul_succ, Nat.mul_assoc, ← Nat.pow_succ (m+1) o]
    have h1 : m^(o+1) * m = m^(o+2) := (Nat.pow_succ m (o+1)).symm
    have h2 : (o+2) * (m+1)^(o+1) = (o+1) * (m+1)^(o+1) + (m+1)^(o+1) :=
      Nat.succ_mul _ _
    calc (m+1)^(o+2) = (m+1)^(o+1) * (m+1) := Nat.pow_succ _ _
      _ ≤ (m^(o+1) + (o+1) * (m+1)^o) * (m+1) := Nat.mul_le_mul_right _ ih
      _ = m^(o+1) * m + m^(o+1) + (o+1) * (m+1)^(o+1) := expand
      _ ≤ m^(o+2) + (o+2) * (m+1)^(o+1) := by omega

/-- With no odd step the orbit just divides by `2^k`. -/
theorem even_run (n k : Nat) (h : odds n k = 0) : run n k * 2^k = n := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    rw [odds] at h
    have he : n % 2 = 0 := by omega
    have hs : 2 * step n = n := by unfold step; split <;> omega
    have r := ih (step n) (by omega)
    have assoc : run (step n) k * (2^k * 2) = run (step n) k * 2^k * 2 :=
      (Nat.mul_assoc _ _ _).symm
    rw [run, Nat.pow_succ]
    omega

/-- A nontrivial cycle has at least one odd step. -/
theorem cycle_odds_pos (n k : Nat) (hn : 0 < n) (hk : 0 < k) (cyc : run n k = n) :
    0 < odds n k := by
  apply Classical.byContradiction
  intro h
  have r := even_run n k (by omega)
  rw [cyc] at r
  have h2 : 2 ≤ 2^k := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have : n * 2 ≤ n * 2^k := Nat.mul_le_mul_left n h2
  omega

/-- **Cycle minimum cap.** On a nontrivial ordinary cycle all of whose values
are at least `n`, the minimum satisfies `n ≤ o * 4^(o-1)`, with `o` the number
of odd steps in the lap. No bound for linear forms in logarithms is used. -/
theorem cycle_min_cap (n k : Nat) (hn : 0 < n) (hk : 0 < k) (cyc : run n k = n)
    (hmin : ∀ t, t < k → n ≤ run n t) :
    n ≤ odds n k * 4^(odds n k - 1) := by
  have hopos := cycle_odds_pos n k hn hk cyc
  obtain ⟨p, hp⟩ : ∃ p, odds n k = p + 1 := ⟨odds n k - 1, by omega⟩
  have ratio := cycle_ratio n k hn hk cyc
  have bound := cycle_bound n k n hn cyc hmin
  have step1 : (3^(odds n k) + 1) * n^(odds n k) ≤ (3*n+1)^(odds n k) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) bound
  have step2 : (3*n+1)^(odds n k) ≤ (3*n)^(odds n k) + (odds n k) * (3*n+1)^p := by
    rw [hp]; exact succ_pow_le (3*n) p
  have expand : (3*n)^(odds n k) = 3^(odds n k) * n^(odds n k) := Nat.mul_pow 3 n _
  have step3 : n^(odds n k) ≤ (odds n k) * (3*n+1)^p := by
    rw [expand] at step2
    rw [Nat.add_mul, Nat.one_mul] at step1
    omega
  have step4 : (3*n+1)^p ≤ 4^p * n^p := by
    calc (3*n+1)^p ≤ (4*n)^p := Nat.pow_le_pow_left (by omega) p
      _ = 4^p * n^p := Nat.mul_pow 4 n p
  have hnp : 0 < n^p := Nat.pow_pos hn
  have final : n * n^p ≤ (odds n k) * 4^p * n^p := by
    calc n * n^p = n^(p+1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ = n^(odds n k) := by rw [hp]
      _ ≤ (odds n k) * (3*n+1)^p := step3
      _ ≤ (odds n k) * (4^p * n^p) := Nat.mul_le_mul_left _ step4
      _ = (odds n k) * 4^p * n^p := (Nat.mul_assoc _ _ _).symm
  have cancel := Nat.le_of_mul_le_mul_right final hnp
  rw [hp] at cancel
  rw [hp]
  simpa using cancel

/-- **Combined ceiling.** A state `N = odds n i` odd steps past the minimum `n`
of a nontrivial cycle obeys `2^N * (state + 3) ≤ 3^N * (o * 4^(o-1) + 3)`. -/
theorem cycle_height_cap (n k i : Nat) (hn : 0 < n) (hk : 0 < k) (cyc : run n k = n)
    (hmin : ∀ t, t < k → n ≤ run n t) :
    2^(odds n i) * (run n i + 3)
      ≤ 3^(odds n i) * (odds n k * 4^(odds n k - 1) + 3) := by
  have cap := cycle_min_cap n k hn hk cyc hmin
  exact Nat.le_trans (envelope n i) (Nat.mul_le_mul_left _ (by omega))

/-- The odd count is monotone along the orbit. -/
theorem odds_mono (n i k : Nat) (h : i ≤ k) : odds n i ≤ odds n k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  rw [odds_add]
  omega

/-- **Unconditional lap ceiling.** Every value of a nontrivial ordinary cycle
with `o` odd steps satisfies `2^o * (value + 3) ≤ 3^o * (o * 4^(o-1) + 3)`,
hence `value < o * 6^o`. No Diophantine input and no verified range. -/
theorem cycle_lap_ceiling (n k i : Nat) (hn : 0 < n) (hk : 0 < k) (hi : i ≤ k)
    (cyc : run n k = n) (hmin : ∀ t, t < k → n ≤ run n t) :
    2^(odds n k) * (run n i + 3)
      ≤ 3^(odds n k) * (odds n k * 4^(odds n k - 1) + 3) := by
  have hle : odds n i ≤ odds n k := odds_mono n i k hi
  obtain ⟨d, hd⟩ : ∃ d, odds n k = odds n i + d := ⟨odds n k - odds n i, by omega⟩
  have cap := cycle_height_cap n k i hn hk cyc hmin
  have grow : 2^d * (3^(odds n i) * (odds n k * 4^(odds n k - 1) + 3))
      ≤ 3^d * (3^(odds n i) * (odds n k * 4^(odds n k - 1) + 3)) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
  calc 2^(odds n k) * (run n i + 3)
      = 2^d * (2^(odds n i) * (run n i + 3)) := by
        rw [hd, Nat.pow_add, Nat.mul_comm (2^(odds n i)) (2^d), Nat.mul_assoc]
    _ ≤ 2^d * (3^(odds n i) * (odds n k * 4^(odds n k - 1) + 3)) :=
        Nat.mul_le_mul_left _ cap
    _ ≤ 3^d * (3^(odds n i) * (odds n k * 4^(odds n k - 1) + 3)) := grow
    _ = 3^(odds n k) * (odds n k * 4^(odds n k - 1) + 3) := by
        rw [hd, Nat.pow_add, Nat.mul_comm (3^(odds n i)) (3^d), Nat.mul_assoc]

end Collatz.HeightCap
