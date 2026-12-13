import Sieve.Bonferroni
import Sieve.Large

/-! The sieve count of Collatz/A5.md, section 4: truncated
inclusion–exclusion over small primes, union bound over large ones. -/
namespace Collatz.SieveProof
open Finset

lemma dvd_prod_iff (g C : ℕ) (J : Finset ℕ) (hJ : ∀ p ∈ J, p.Prime) :
    g * ∏ p ∈ J, p ∣ C ↔ g ∣ C ∧ ∀ p ∈ J, g*p ∣ C := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [prod_insert ha]
    constructor
    · intro h
      have h1 : g * ∏ p ∈ J, p ∣ C := Dvd.dvd.trans ⟨a, by ring⟩ h
      have h2 : g * a ∣ C := Dvd.dvd.trans ⟨∏ p ∈ J, p, by ring⟩ h
      refine ⟨(ih (fun p hp => hJ p (mem_insert_of_mem hp))).1 h1 |>.1, ?_⟩
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact h2
      · exact ((ih (fun p hp => hJ p (mem_insert_of_mem hp))).1 h1).2 p hp
    · rintro ⟨hg, hall⟩
      have h1 : g * ∏ p ∈ J, p ∣ C :=
        (ih (fun p hp => hJ p (mem_insert_of_mem hp))).2 ⟨hg, fun p hp => hall p (mem_insert_of_mem hp)⟩
      have h2 : g * a ∣ C := hall a (mem_insert_self a J)
      have cop : Nat.Coprime (∏ p ∈ J, p) a := by
        apply Nat.Coprime.prod_left
        intro p hp
        exact (Nat.coprime_primes (hJ p (mem_insert_of_mem hp)) (hJ a (mem_insert_self a J))).2
          (fun e => ha (e ▸ hp))
      have := Nat.lcm_dvd h1 h2
      rw [Nat.lcm_mul_left, cop.lcm_eq_mul] at this
      simpa [mul_comm, mul_left_comm, mul_assoc] using this

lemma sieve_count {ι : Type*} [Fintype ι] (C : ι → ℕ) (g : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {R : ℕ} (hR : Odd R) :
    ∑ J ∈ S.powerset with J.card ≤ R, (-1:ℤ)^J.card * #{ε | g * ∏ p ∈ J, p ∣ C ε} ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} := by
  classical
  simp only [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro ε _
  by_cases hg : g ∣ C ε
  · let T := S.filter (fun p => g*p ∣ C ε)
    have e : ∑ J ∈ S.powerset with J.card ≤ R,
        (-1:ℤ)^J.card * ((if g * ∏ p ∈ J, p ∣ C ε then 1 else 0 : ℕ) : ℤ) =
        ∑ J ∈ T.powerset with J.card ≤ R, (-1:ℤ)^J.card := by
      rw [sum_filter, sum_filter]
      symm
      apply sum_subset_zero_on_sdiff
      · intro J; simp only [mem_powerset, T]; intro h; exact h.trans (filter_subset _ _)
      · intro J hJ
        simp only [mem_sdiff, mem_powerset, T] at hJ
        have : ¬ g * ∏ p ∈ J, p ∣ C ε := by
          rw [dvd_prod_iff g _ J (fun p hp => hS p (hJ.1 hp))]
          rintro ⟨_, h⟩
          exact hJ.2 (fun p hp => mem_filter.2 ⟨hJ.1 hp, h p hp⟩)
        simp [this]
      · intro J hJ
        simp only [mem_powerset, T] at hJ
        have : g * ∏ p ∈ J, p ∣ C ε := by
          rw [dvd_prod_iff g _ J (fun p hp => hS p (hJ.trans (filter_subset _ _) hp))]
          exact ⟨hg, fun p hp => (mem_filter.1 (hJ hp)).2⟩
        simp [this]
    rw [e]
    refine (trunc_le T hR).trans ?_
    by_cases hT : T = ∅
    · have : ∀ p ∈ S, ¬ g*p ∣ C ε := by
        intro p hp h
        have : p ∈ T := mem_filter.2 ⟨hp, h⟩
        simp [hT] at this
      rw [if_pos (show g ∣ C ε ∧ ∀ p ∈ S, ¬g * p ∣ C ε from ⟨hg, this⟩)]; simp [hT]
    · simp only [hT, ite_false]
      positivity
  · have : ∀ J : Finset ℕ, ¬ g * ∏ p ∈ J, p ∣ C ε := fun J h => hg (Dvd.dvd.trans ⟨_, rfl⟩ h)
    simp [this, hg]

/-- Subsets of size at most R of an m-element set: at most (m+1)^R. -/
lemma card_small_subsets (S : Finset ℕ) (R : ℕ) :
    #{J ∈ S.powerset | J.card ≤ R} ≤ (S.card+1)^R := by
  have sub : {J ∈ S.powerset | J.card ≤ R} ⊆ (range (R+1)).biUnion (fun j => S.powersetCard j) := by
    intro J hJ
    simp only [mem_filter, mem_powerset] at hJ
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨J.card, by omega, hJ.1, rfl⟩
  calc #{J ∈ S.powerset | J.card ≤ R}
      ≤ ∑ j ∈ range (R+1), (S.powersetCard j).card := (card_le_card sub).trans card_biUnion_le
    _ = ∑ j ∈ range (R+1), S.card.choose j := by simp [card_powersetCard]
    _ ≤ ∑ j ∈ range (R+1), S.card^j * 1^(R-j) * R.choose j := by
        apply sum_le_sum; intro j hj
        simp only [one_pow, mul_one]
        have : 1 ≤ R.choose j := Nat.choose_pos (by simp at hj; omega)
        calc S.card.choose j ≤ S.card^j := Nat.choose_le_pow _ _
          _ ≤ S.card^j * R.choose j := Nat.le_mul_of_pos_right _ this
    _ = (S.card+1)^R := (add_pow _ _ _).symm

lemma κ_twelve : κ^12 ≤ 1/2 := by
  have h2 : κ^2 ≤ 7/8 := by
    have : κ^2 = 1/2 + Real.cos (2*(Real.pi/8))/2 := Real.cos_sq _
    rw [this, show 2*(Real.pi/8) = Real.pi/4 by ring, Real.cos_pi_div_four]
    have : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have : κ^12 = (κ^2)^6 := by ring
  rw [this]
  calc (κ^2)^6 ≤ (7/8)^6 := by gcongr
    _ ≤ 1/2 := by norm_num

end Collatz.SieveProof
