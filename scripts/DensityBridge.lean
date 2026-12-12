import obstructions.density.TopBit
import obstructions.density.Balanced
import obstructions.density.Compression
import obstructions.density.LogGap
import CollatzPosDens.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Optional Mathlib compatibility check against Axiom Math's endpoint theorem.
The argument below needs only their definitions. The theorem itself is
an explicit parameter, so this file does not certify the upstream proof.
-/
namespace Collatz.LogGap
open Finset

def EndpointStatement : Prop := ∀ {t : ℕ}, ¬3 ∣ t → ∀ N : ℕ,
    ⌊collatzDensityDep t * N⌋₊ ≤
    #{n ∈ range N | Odd n ∧ ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
      ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊}

private theorem rounding (c : ℝ) (p : 0 < c) :
    ∃ D : ℕ, ∀ N ≥ D, N ≤ D*⌊c*N⌋₊ := by
  obtain ⟨D,d⟩ := exists_nat_gt (2/c)
  have e := (div_lt_iff₀ p).mp d
  refine ⟨D,fun N h => ?_⟩
  have n : (D : ℝ) ≤ N := by exact_mod_cast h
  have b := Nat.lt_floor_add_one (c*N)
  have q := mul_lt_mul_of_pos_right b (show 0 < (D : ℝ) by
    exact lt_trans (by positivity) d)
  have w := mul_le_mul_of_nonneg_right (le_of_lt e) (Nat.cast_nonneg (α:=ℝ) N)
  have r : (N : ℝ) ≤ D*(⌊c*N⌋₊ : ℝ) := by linarith
  exact_mod_cast r

private theorem to_visits {n m t : ℕ} (h : ReachWithin collatz m n t) : visits n m := by
  obtain ⟨r,lim,e⟩ := h
  refine ⟨r,Eq.trans ?_ e⟩
  clear lim e
  induction r with
  | zero => rfl
  | succ r ih => rw [Nat.repeat,Function.iterate_succ_apply',ih]; rfl

private theorem real_density (t k : ℕ) (p : 0 < t) :
    ∃ D : ℕ, ∀ N ≥ D, N ≤ D*⌊(1 / ((t : ℝ) ^ (25 / 11 : ℝ) * 2 ^ k))*N⌋₊ := by
  apply rounding
  positivity

theorem of_endpoint (h : EndpointStatement) : DensityInput := by
  intro t u
  have ht : ¬3 ∣ t := fun v => u (Nat.mod_eq_zero_of_dvd v)
  have p : 0 < t := by omega
  obtain ⟨D,f⟩ := real_density t (2^2^163) p
  refine ⟨D,fun N l => ?_⟩
  let xs := (range N).filter (fun n => Odd n ∧
    ReachWithin collatz t n ⌊(10.46 : ℝ) * Real.log (n / t)⌋₊ ∧
    ReachWithin collatzAccel (t / 2 ^ padicValNat 2 t) n ⌊(3.4881 : ℝ) * Real.log (n / t)⌋₊)
  refine ⟨xs.toList,⟨xs.nodup_toList,?_⟩,?_⟩
  · intro n hn
    obtain ⟨a,b,c,_⟩ := mem_filter.mp (mem_toList.mp hn)
    exact ⟨Nat.odd_iff.mp b,mem_range.mp a,to_visits c⟩
  rw [length_toList]
  exact Nat.le_trans (f _ l) (Nat.mul_le_mul_left D (h ht N))

theorem endpoint_log_iff (h : EndpointStatement) : Conjecture ↔ Test :=
  log_iff (of_endpoint h)

theorem endpoint_packet_iff (h : EndpointStatement) : Conjecture ↔ Compression.Test :=
  Compression.packet_iff (of_endpoint h)

theorem endpoint_balanced_iff (h : EndpointStatement) : Conjecture ↔ Balanced.Test :=
  Balanced.balanced_iff (of_endpoint h)

theorem endpoint_top_iff (h : EndpointStatement) : Conjecture ↔ TopBit.Test :=
  TopBit.top_iff (of_endpoint h)

#print axioms endpoint_top_iff
#print axioms endpoint_balanced_iff
#print axioms endpoint_packet_iff
#print axioms endpoint_log_iff
end Collatz.LogGap
