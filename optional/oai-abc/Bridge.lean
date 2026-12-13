import Mathlib
import Collatz.ABC
import OAI.NumberTheory.ABC.Effective.Main

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

/-- Every prime factor of a·b·c divides R, so the radical divides R. -/
theorem radical_le {n R k : ℕ} (hR : 0 < R) (h : n ∣ R ^ k) :
    radical n ≤ R := by
  apply Nat.le_of_dvd hR
  unfold radical
  have sub : n.primeFactors ⊆ R.primeFactors := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have d : p ∣ R ^ k := dvd_trans (Nat.dvd_of_mem_primeFactors hp) h
    exact Nat.mem_primeFactors.mpr ⟨pp, pp.dvd_of_dvd_pow d, by omega⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd R)

/-- The project's hypothesis `Collatz.Diophantine.ABC q B` holds for every q,
with B = cutoff(1/q)^q, by Theorem A of the openai/math release. -/
theorem collatz_abc (q : ℕ) : ∃ B, Collatz.Diophantine.ABC q B := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨1, fun a b R k _ _ hR _ _ => ?_⟩
    simpa using (show 1 ≤ R by omega)
  refine ⟨(cutoff (1 / (q : ℝ))) ^ q, fun a b R k ha hb hR hcop hdiv => ?_⟩
  have hδ : (0 : ℝ) < 1 / q := by positivity
  have e := explicit_abc_bound (1 / (q : ℝ)) hδ a b (a + b) ha hb rfl hcop
  have r := radical_le hR hdiv
  set K : ℕ := cutoff (1 / (q : ℝ))
  have rR : (radical (a * b * (a + b)) : ℝ) ≤ R := by exact_mod_cast r
  have r0 : (0 : ℝ) ≤ radical (a * b * (a + b)) := by positivity
  have step : ((a + b : ℕ) : ℝ) ≤ K * (R : ℝ) ^ (1 + 1 / (q : ℝ)) :=
    le_trans e (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow r0 rR (by positivity)) (by positivity))
  have c0 : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by positivity
  have pw := pow_le_pow_left₀ c0 step q
  rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 + 1 / (q : ℝ))) q,
    ← Real.rpow_mul (by positivity)] at pw
  have ex : (1 + 1 / (q : ℝ)) * (q : ℝ) = ((q + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [ex, Real.rpow_natCast] at pw
  exact_mod_cast pw

/-- Audit target. -/
theorem collatz_abc_all : ∀ q, ∃ B, Collatz.Diophantine.ABC q B := collatz_abc

#print axioms collatz_abc_all
