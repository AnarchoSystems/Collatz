import Mathlib
import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc

open NumberField IsDedekindDomain Rat.HeightOneSpectrum
open OAI.NumberTheory.Vojta.Unbounded

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- At a prime not dividing the integer a, its valuation is one. -/
lemma val_eq_one (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ)
    (h : ¬ ((natGenerator v : ℕ) : ℤ) ∣ a) : v.valuation ℚ (a : ℚ) = 1 := by
  rw [(valuation_equiv_padicValuation v).eq_one_iff_eq_one, Rat.padicValuation_cast,
    Int.padicValuation_eq_one_iff]
  exact h

/-- The norm of a height one prime of 𝓞 ℚ is at most its generator. -/
lemma absNorm_le (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal ≤ natGenerator v := by
  have pp := prime_natGenerator v
  have mem : ((natGenerator v : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    have h := (natGenerator_dvd_iff v (n := natGenerator v)).mp dvd_rfl
    rw [Ideal.mem_map_of_equiv] at h
    obtain ⟨y, hy, e⟩ := h
    have : y = ((natGenerator v : ℕ) : 𝓞 ℚ) :=
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by rw [e, map_natCast])
    rwa [← this]
  have le : Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem _).mpr mem
  have d := Ideal.absNorm_dvd_absNorm_of_le le
  rw [Ideal.absNorm_span_singleton] at d
  have nrm : Algebra.norm ℤ ((natGenerator v : ℕ) : 𝓞 ℚ) = (natGenerator v : ℤ) := by
    rw [show ((natGenerator v : ℕ) : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (natGenerator v : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
  rw [nrm, Int.natAbs_natCast] at d
  exact Nat.le_of_dvd pp.pos d

/-- The release's radical of an integer tuple is at most log R when every
prime factor of every entry divides R. -/
lemma radical_le_log {ι : Type} [Fintype ι] (a : ι → ℤ) (R : ℕ) (hR : 0 < R)
    (supp : ∀ i (p : ℕ), p.Prime → (p : ℤ) ∣ a i → p ∣ R) :
    radical (fun i => (a i : ℚ)) ≤ Real.log R := by
  classical
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
    R.primeFactors.attach.image (fun p => primesEquiv.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩)
  let f : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (a i : ℚ) = v.valuation ℚ (a j : ℚ)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ ℚ
  have sub : Function.support f ⊆ S := by
    intro v hv
    by_contra hS
    apply hv
    have nd : ¬ natGenerator v ∣ R := by
      intro d
      apply hS
      refine Finset.mem_image.mpr ⟨⟨natGenerator v, Nat.mem_primeFactors.mpr
        ⟨prime_natGenerator v, d, by omega⟩⟩, Finset.mem_attach _ _, ?_⟩
      exact (Equiv.symm_apply_eq _).mpr rfl
    have one : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := fun i =>
      val_eq_one v (a i) (fun d => nd (supp i _ (prime_natGenerator v) d))
    simp [f, one]
  have eq : radical (fun i => (a i : ℚ)) = ∑ v ∈ S, f v := by
    unfold radical
    rw [← finsum_eq_sum_of_support_subset f sub]
    simp only [f, Module.finrank_self]
  rw [eq]
  have bound : ∀ v ∈ S, f v ≤ Real.log (natGenerator v) := by
    intro v _
    have l : Real.log (Ideal.absNorm v.asIdeal) ≤ Real.log (natGenerator v) := by
      rcases Nat.eq_zero_or_pos (Ideal.absNorm v.asIdeal) with z | p
      · rw [z]; simp; exact Real.log_nonneg (by exact_mod_cast (prime_natGenerator v).one_lt.le)
      exact Real.log_le_log (by exact_mod_cast p) (by exact_mod_cast absNorm_le v)
    have l0 : 0 ≤ Real.log (natGenerator v) :=
      Real.log_nonneg (by exact_mod_cast (prime_natGenerator v).one_lt.le)
    simp only [f, Module.finrank_self, Nat.cast_one, div_one]
    split_ifs
    · exact l0
    · exact l
  apply le_trans (Finset.sum_le_sum bound)
  have img : ∑ v ∈ S, Real.log (natGenerator v) = ∑ p ∈ R.primeFactors, Real.log p := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_attach R.primeFactors]
      apply Finset.sum_congr rfl
      intro p _
      congr 2
      have := congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
        ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩)
      exact this
    · intro x _ y _ e
      exact Subtype.ext (by simpa using congrArg Subtype.val (primesEquiv.symm.injective e))
  rw [img, ← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rw [← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact_mod_cast Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)

/-- Sharp higher abc of the openai/math release, specialized to coprime
integer tuples over ℚ: for n+1 nonzero integers with sum zero and gcd one,
off the exceptional hypersurface P = 0, the logarithm of the largest
absolute value is at most (1+ε)·log R + C, where R is any positive integer
divisible by every prime factor of every entry. -/
theorem higher_abc_int (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ (n = 2 → P = 1) ∧ ∃ C : ℝ,
      ∀ (a : Fin (n+1) → ℤ) (R : ℕ), 0 < R → ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
        Finset.univ.gcd a = 1 →
        (∀ i (p : ℕ), p.Prime → (p : ℤ) ∣ a i → p ∣ R) →
        MvPolynomial.aeval (fun i => (a (Fin.castSucc i) : ℚ)) P ≠ 0 →
        Real.log (((⨆ i, |a i|) : ℤ) : ℝ) ≤ (1 + ε) * Real.log R + C := by
  obtain ⟨P, hP, -, h2, hu⟩ := sharp_higher_abc n hn ε hε 1 le_rfl
  obtain ⟨C, hC⟩ := hu 1 one_pos
  refine ⟨P, hP, h2, (1 + ε) * charge ℚ ℚ + C * cost 1 ℚ, ?_⟩
  intro a R hR hs hne hg hsupp hPa
  let a' : Fin (n+1) → ℚ := fun i => (a i : ℚ)
  have s' : ∑ i, a' i = 0 := by
    simp only [a']; exact_mod_cast hs
  have ne' : ∀ i, a' i ≠ 0 := fun i => by simp [a', hne i]
  have fr : Module.finrank ℚ (ratioField ℚ a') ≤ 1 := by
    have := Submodule.finrank_le (R := ℚ) (M := ℚ)
      (ratioField ℚ a').toSubalgebra.toSubmodule
    simpa using this
  have main := hC ℚ ℚ a' s' ne' hPa fr
  have th : tupleHeight a' = Real.log (((⨆ i, |a i|) : ℤ) : ℝ) := by
    unfold tupleHeight
    rw [Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight_eq_max_abs_of_gcd_eq_one hg
  have rad := radical_le_log a R hR hsupp
  rw [th] at main
  have e1 : 0 < 1 + ε := by linarith
  nlinarith [mul_le_mul_of_nonneg_left rad e1.le]

#print axioms higher_abc_int
