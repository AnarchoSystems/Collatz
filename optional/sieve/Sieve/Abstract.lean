import Sieve.Main

/-! `core` with the Fourier and large-prime estimates as hypotheses, for
any integer-valued C on {0,1}^n (queue item F2, step 4). -/
namespace Collatz.SieveProof
open Finset

/-- The sieve lower bound from abstract Fourier and large-prime estimates. -/
theorem core_abstract {n : ℕ} (C : (Fin n → Bool) → ℕ) (g l R : ℕ) (S : Finset ℕ) (g0 : 0 < g)
    (hS : ∀ p ∈ S, p.Prime) (hR : Odd R) (E Λ : ℝ) (Λ0 : 0 ≤ Λ)
    (four : ∀ J ⊆ S.filter (· < 4^l), J.card ≤ R →
      |(#{ε | g * ∏ p ∈ J, p ∣ C ε} : ℝ) - 2^n/(g * ∏ p ∈ J, (p:ℝ))| ≤ E)
    (large : ∀ p ∈ S, 4^l ≤ p → (#{ε | p ∣ C ε} : ℝ) ≤ Λ) :
    let Small := S.filter (· < 4^l)
    let m := Small.card
    2^n/g * (1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m:ℝ)+1)^R * E - S.card * Λ ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} := by
  intro Small m
  have sP : ∀ p ∈ Small, p.Prime := fun p hp => hS p (mem_filter.1 hp).1
  -- (a) large primes
  have large' : #{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} +
        ∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} := by
    refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    intro ε hε
    simp only [mem_filter, mem_univ, true_and] at hε
    by_cases h : ∀ p ∈ S, ¬ g*p ∣ C ε
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hε.1, h⟩)
    · push Not at h
      obtain ⟨p, hp, hd⟩ := h
      have : 4^l ≤ p := by
        by_contra lt
        exact hε.2 p (mem_filter.2 ⟨hp, by omega⟩) hd
      apply mem_union_right
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨p, ⟨hp, this⟩, Dvd.dvd.trans (Dvd.intro_left g rfl) hd⟩
  have largeR : (#{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} : ℝ) - S.card * Λ ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} := by
    have b : (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ) ≤ S.card * Λ := by
      have L0 : ∀ p ∈ S.filter (4^l ≤ ·), (#{ε : Fin n → Bool | p ∣ C ε} : ℝ) ≤ Λ :=
        fun p hp => large p (mem_filter.1 hp).1 (mem_filter.1 hp).2
      calc (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ)
          ≤ ∑ p ∈ S.filter (4^l ≤ ·), Λ := sum_le_sum L0
        _ = (S.filter (4^l ≤ ·)).card * Λ := by simp
        _ ≤ S.card * Λ := by
            gcongr; exact filter_subset _ _
    have := large'
    have : (#{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} : ℝ) ≤
        #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} +
        (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ) := by
      exact_mod_cast large'
    linarith
  -- (b) Bonferroni over small primes
  have bon := sieve_count C g Small sP hR
  have bonR : (∑ J ∈ Small.powerset with J.card ≤ R,
      (-1:ℝ)^J.card * (#{ε | g * ∏ p ∈ J, p ∣ C ε} : ℝ)) ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} := by
    exact_mod_cast bon
  -- (d) Fourier for each small modulus
  have four' : ∀ J ∈ Small.powerset.filter (·.card ≤ R),
      (-1:ℝ)^J.card * (2^n/(g * ∏ p ∈ J, (p:ℝ))) - E ≤
        (-1:ℝ)^J.card * (#{ε | g * ∏ p ∈ J, p ∣ C ε} : ℝ) := by
    intro J hJ
    obtain ⟨hJS, hJR⟩ := mem_filter.1 hJ
    rw [mem_powerset] at hJS
    exact signed_close J.card (four J hJS hJR)
  -- (e) the main term is a truncation
  have main : ∑ J ∈ Small.powerset with J.card ≤ R, (-1:ℝ)^J.card * (2^n/(g * ∏ p ∈ J, (p:ℝ))) =
      2^n/g * trunc R (fun p : ℕ => 1/(p:ℝ)) Small := by
    rw [trunc, mul_sum, sum_filter]
    apply sum_congr rfl
    intro J _
    split_ifs
    · rw [prod_div_distrib, prod_const_one]; field_simp
    · simp
  -- (f) the truncation is close to the product
  have sm2 : ∀ p ∈ Small, 2 ≤ p := fun p hp => (sP p hp).two_le
  have tl := trunc_lower (fun p : ℕ => 1/(p:ℝ)) Small (fun p _ => by positivity)
    (fun p hp => by
      have : (1:ℝ) ≤ p := by exact_mod_cast (sm2 p hp).trans' (by norm_num)
      simpa using inv_le_one_of_one_le₀ this) hR
  have ⟨P, L⟩ := prod_sum_bounds Small sm2
  have s0 : 0 ≤ ∑ p ∈ Small, 1/(p:ℝ) := sum_nonneg (fun p _ => by positivity)
  have tail : (∑ p ∈ Small, 1/(p:ℝ))^(R+1)/(R+1).factorial ≤
      Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial := by
    gcongr
  have tr : 1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial ≤ trunc R (fun p : ℕ => 1/(p:ℝ)) Small := by
    linarith
  -- (g) number of small moduli
  have cJ : (#{J ∈ Small.powerset | J.card ≤ R} : ℝ) ≤ ((m:ℝ)+1)^R := by
    exact_mod_cast card_small_subsets Small R
  have fsum := sum_le_sum four'
  rw [sum_sub_distrib, main, sum_const, nsmul_eq_mul] at fsum
  have E0 : 0 ≤ E := le_trans (abs_nonneg _) (four ∅ (empty_subset _) (Nat.zero_le _))
  have g0' : (0:ℝ) < 2^n/g := by positivity
  have := mul_le_mul_of_nonneg_left tr g0'.le
  have := mul_le_mul_of_nonneg_right cJ E0
  linarith

end Collatz.SieveProof
