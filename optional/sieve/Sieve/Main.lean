import Sieve.Count

/-! Assembly of the sieve: a lower bound for the number of good pair choices. -/
namespace Collatz.SieveProof
open Finset

lemma hits_eq (q U A n : ℕ) :
    hits q U A n = #{ε : Fin n → Bool | q ∣ A + U*pairSum n ε} := by
  unfold hits
  congr 1
  apply filter_congr
  intro ε _
  exact ZMod.natCast_eq_zero_iff _ _

lemma signed_close (k : ℕ) {h y E : ℝ} (hc : |h - y| ≤ E) :
    (-1)^k * y - E ≤ (-1)^k * h := by
  have : |(-1:ℝ)^k * (h - y)| = |h - y| := by simp [abs_mul]
  have := neg_abs_le ((-1:ℝ)^k * (h - y))
  linarith [mul_sub ((-1:ℝ)^k) h y]

/-- The core lower bound, divided into the Bonferroni main term, the Fourier
errors of the small moduli and the large-prime union bound. -/
theorem core (g n U A l R H : ℕ) (S : Finset ℕ) (g0 : 0 < g) (g2 : g.Coprime 2) (g3 : g.Coprime 3)
    (hU : ∀ q : ℕ, q.Coprime 2 → q.Coprime 3 → q.Coprime U)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 2 ∧ p.Coprime 3) (hR : Odd R) (hl : l ≤ n)
    (hH : g*(4^l)^R*3^H < 4^H) :
    let Small := S.filter (· < 4^l)
    let m := Small.card
    2^n/g * (1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m:ℝ)+1)^R * (2^n * κ^(n/(H+1))) - S.card * 2^(n-l) ≤
      #{ε : Fin n → Bool | g ∣ A + U*pairSum n ε ∧ ∀ p ∈ S, ¬ g*p ∣ A + U*pairSum n ε} := by
  intro Small m
  set C : (Fin n → Bool) → ℕ := fun ε => A + U*pairSum n ε with hC
  have sP : ∀ p ∈ Small, p.Prime := fun p hp => (hS p (mem_filter.1 hp).1).1
  -- (a) large primes
  have large : #{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} ≤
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
  have largeR : (#{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} : ℝ) - S.card * 2^(n-l) ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} := by
    have b : (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ) ≤ S.card * 2^(n-l) := by
      calc (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ)
          ≤ ∑ p ∈ S.filter (4^l ≤ ·), (2:ℝ)^(n-l) := by
            apply sum_le_sum; intro p hp
            obtain ⟨hpS, hpl⟩ := mem_filter.1 hp
            have hp := hS p hpS
            have := large_count p U A n l (hU p hp.2.1 hp.2.2) hp.2.2 hpl hl
            exact_mod_cast this
        _ = (S.filter (4^l ≤ ·)).card * 2^(n-l) := by simp
        _ ≤ S.card * 2^(n-l) := by
            gcongr; exact filter_subset _ _
    have := large
    have : (#{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} : ℝ) ≤
        #{ε | g ∣ C ε ∧ ∀ p ∈ S, ¬ g*p ∣ C ε} +
        (∑ p ∈ S.filter (4^l ≤ ·), #{ε : Fin n → Bool | p ∣ C ε} : ℝ) := by
      exact_mod_cast large
    linarith
  -- (b) Bonferroni over small primes
  have bon := sieve_count C g Small sP hR
  have bonR : (∑ J ∈ Small.powerset with J.card ≤ R,
      (-1:ℝ)^J.card * (hits (g * ∏ p ∈ J, p) U A n : ℝ)) ≤
      #{ε | g ∣ C ε ∧ ∀ p ∈ Small, ¬ g*p ∣ C ε} := by
    simp only [hits_eq]
    exact_mod_cast bon
  -- (d) Fourier for each small modulus
  have four : ∀ J ∈ Small.powerset.filter (·.card ≤ R),
      (-1:ℝ)^J.card * (2^n/(g * ∏ p ∈ J, (p:ℝ))) - 2^n * κ^(n/(H+1)) ≤
        (-1:ℝ)^J.card * (hits (g * ∏ p ∈ J, p) U A n : ℝ) := by
    intro J hJ
    obtain ⟨hJS, hJR⟩ := mem_filter.1 hJ
    rw [mem_powerset] at hJS
    have hp : ∀ p ∈ J, p.Prime ∧ p.Coprime 2 ∧ p.Coprime 3 := fun p hp => hS p (mem_filter.1 (hJS hp)).1
    have q2 : (g * ∏ p ∈ J, p).Coprime 2 := (Nat.Coprime.mul_right g2.symm (Nat.Coprime.prod_left (fun p h => (hp p h).2.1)).symm).symm
    have q3 : (g * ∏ p ∈ J, p).Coprime 3 := (Nat.Coprime.mul_right g3.symm (Nat.Coprime.prod_left (fun p h => (hp p h).2.2)).symm).symm
    have q0 : g * ∏ p ∈ J, p ≠ 0 :=
      Nat.mul_ne_zero g0.ne' (prod_ne_zero_iff.2 (fun p h => (hp p h).1.ne_zero))
    have : NeZero (g * ∏ p ∈ J, p) := ⟨q0⟩
    have qH : (g * ∏ p ∈ J, p) * 3^H < 4^H := by
      refine lt_of_le_of_lt ?_ hH
      gcongr
      calc ∏ p ∈ J, p ≤ (4^l)^J.card := prod_le_pow_card _ _ _ (fun p h => (mem_filter.1 (hJS h)).2.le)
        _ ≤ (4^l)^R := Nat.pow_le_pow_right (by positivity) hJR
    have := hits_close _ U A n H (hU _ q2 q3) q2 q3 qH
    push_cast at this
    exact signed_close J.card this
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
  have fsum := sum_le_sum four
  rw [sum_sub_distrib, main, sum_const, nsmul_eq_mul] at fsum
  have E0 : 0 ≤ (2:ℝ)^n * κ^(n/(H+1)) := by have := κ_pos; positivity
  have g0' : (0:ℝ) < 2^n/g := by positivity
  have := mul_le_mul_of_nonneg_left tr g0'.le
  have := mul_le_mul_of_nonneg_right cJ E0
  linarith

end Collatz.SieveProof
