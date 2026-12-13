import Mathlib

/-! Section 4 of Collatz/A5.md: truncated inclusion–exclusion. -/
namespace Collatz.SieveProof
open Finset

/-- (B1) Partial alternating sums of binomial coefficients. -/
lemma alt_choose (z R : ℕ) :
    ∑ j ∈ range (R+1), (-1:ℤ)^j * ((z+1).choose j) = (-1)^R * (z.choose R) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', pow_succ]
    push_cast; ring

/-- (B2) For odd R, the truncated count over subsets of T is at most [T = ∅]. -/
lemma trunc_le {α : Type*} [DecidableEq α] (T : Finset α) {R : ℕ} (hR : Odd R) :
    ∑ J ∈ T.powerset with J.card ≤ R, (-1:ℤ)^J.card ≤ if T = ∅ then 1 else 0 := by
  rw [sum_filter]
  have := Finset.sum_powerset_apply_card (f := fun m => if m ≤ R then (-1:ℤ)^m else 0) (x := T)
  rw [this]
  rcases Nat.eq_zero_or_pos T.card with h|h
  · rw [card_eq_zero] at h; subst h; simp
  · obtain ⟨z,hz⟩ : ∃ z, T.card = z+1 := ⟨T.card-1, by omega⟩
    have ne : T ≠ ∅ := by intro e; subst e; simp at hz
    rw [if_neg ne, hz]
    have : ∑ m ∈ range (z+1+1), ((z+1).choose m) • (if m ≤ R then (-1:ℤ)^m else 0) =
        ∑ j ∈ range (R+1), (-1:ℤ)^j * ((z+1).choose j) := by
      simp only [nsmul_eq_mul, mul_ite, mul_zero]
      rw [← sum_filter]
      simp only [mul_comm _ ((-1:ℤ)^_)]
      apply sum_subset
      · intro a; simp only [mem_filter, mem_range]; omega
      · intro a ha hn
        simp only [mem_filter, mem_range, not_and] at ha hn
        have : z+1 < a := by by_contra h; exact hn (by omega) (by omega)
        rw [Nat.choose_eq_zero_of_lt this]; simp
    rw [this, alt_choose, Odd.neg_one_pow hR]
    simp

/-- The inclusion–exclusion sum over subsets of size at most R. -/
noncomputable def trunc {α : Type*} (R : ℕ) (x : α → ℝ) (S : Finset α) : ℝ :=
  ∑ J ∈ S.powerset, if J.card ≤ R then (-1)^J.card * ∏ p ∈ J, x p else 0

lemma trunc_zero {α : Type*} (x : α → ℝ) (S : Finset α) : trunc 0 x S = 1 := by
  unfold trunc
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro J _ h; simp [card_eq_zero, h]
  · simp

lemma trunc_empty {α : Type*} (R : ℕ) (x : α → ℝ) : trunc R x ∅ = 1 := by
  simp [trunc]

lemma trunc_insert {α : Type*} [DecidableEq α] (R : ℕ) (x : α → ℝ) {S : Finset α} {a : α}
    (ha : a ∉ S) : trunc (R+1) x (insert a S) = trunc (R+1) x S - x a * trunc R x S := by
  unfold trunc
  rw [sum_powerset_insert ha, sub_eq_add_neg, mul_sum, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro J hJ
  have : a ∉ J := fun h => ha (mem_powerset.1 hJ h)
  rw [card_insert_of_notMem this, prod_insert this]
  by_cases h : J.card ≤ R
  · rw [if_pos (by omega), if_pos h]; ring
  · rw [if_neg (by omega), if_neg h]; ring

lemma bernoulli (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (N : ℕ) :
    s^(N+1) + (N+1)*x*s^N ≤ (s+x)^(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : 0 ≤ x^2*(N+1)*s^N := by positivity
    push_cast at ih ⊢
    have m := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ s+x)
    rw [pow_succ (s+x) (N+1), pow_succ s (N+1)]
    rw [pow_succ s N] at m ⊢
    generalize s^N = u at *
    generalize (s+x)^(N+1) = Y at *
    nlinarith

/-- Bonferroni: the truncation error alternates in sign with R and is
bounded by (Σ x)^(R+1)/(R+1)!. -/
lemma trunc_error {α : Type*} [DecidableEq α] (x : α → ℝ) (S : Finset α)
    (h0 : ∀ p ∈ S, 0 ≤ x p) (h1 : ∀ p ∈ S, x p ≤ 1) :
    (0 ≤ ∏ p ∈ S, (1 - x p) ∧ ∏ p ∈ S, (1 - x p) ≤ 1) ∧
    ∀ R, 0 ≤ (-1)^(R+1) * (∏ p ∈ S, (1 - x p) - trunc R x S) ∧
      (-1)^(R+1) * (∏ p ∈ S, (1 - x p) - trunc R x S) ≤ (∑ p ∈ S, x p)^(R+1)/(R+1).factorial := by
  induction S using Finset.induction_on with
  | empty => simp [trunc_empty]
  | insert a S ha ih =>
    have ⟨⟨P0,P1⟩, E⟩ := ih (fun p hp => h0 p (mem_insert_of_mem hp))
      (fun p hp => h1 p (mem_insert_of_mem hp))
    have xa0 := h0 a (mem_insert_self a S)
    have xa1 := h1 a (mem_insert_self a S)
    have s0 : 0 ≤ ∑ p ∈ S, x p := sum_nonneg (fun p hp => h0 p (mem_insert_of_mem hp))
    rw [prod_insert ha, sum_insert ha]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    intro R
    cases R with
    | zero =>
      have := E 0
      simp only [trunc_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at this ⊢
      constructor <;> nlinarith
    | succ r =>
      rw [trunc_insert r x ha]
      have e1 := E (r+1)
      have e0 := E r
      set P := ∏ p ∈ S, (1 - x p)
      set s := ∑ p ∈ S, x p
      have key : (-1:ℝ)^(r+1+1) * ((1 - x a) * P - (trunc (r+1) x S - x a * trunc r x S)) =
          (-1)^(r+1+1) * (P - trunc (r+1) x S) + x a * ((-1)^(r+1) * (P - trunc r x S)) := by
        rw [pow_succ]; ring
      rw [key]
      constructor
      · nlinarith [mul_nonneg xa0 e0.1]
      · have b := bernoulli s (x a) s0 xa0 (r+1)
        have f : ((r+1+1).factorial : ℝ) = (r+2) * (r+1).factorial := by
          rw [Nat.factorial_succ]; push_cast; ring
        have fp : (0:ℝ) < (r+1).factorial := by exact_mod_cast Nat.factorial_pos _
        rw [f, add_comm (x a) s]
        rw [le_div_iff₀ (by positivity)]
        have u := e1.2; rw [f, le_div_iff₀ (by positivity)] at u
        have v := e0.2; rw [le_div_iff₀ fp] at v
        have v' := mul_le_mul_of_nonneg_left v xa0
        push_cast at b
        nlinarith

/-- For odd R the truncation is a lower bound up to the Bonferroni tail. -/
lemma trunc_lower {α : Type*} [DecidableEq α] (x : α → ℝ) (S : Finset α)
    (h0 : ∀ p ∈ S, 0 ≤ x p) (h1 : ∀ p ∈ S, x p ≤ 1) {R : ℕ} (hR : Odd R) :
    ∏ p ∈ S, (1 - x p) - (∑ p ∈ S, x p)^(R+1)/(R+1).factorial ≤ trunc R x S := by
  have := ((trunc_error x S h0 h1).2 R).2
  rw [Even.neg_one_pow (by simpa [Nat.even_add_one] using hR), one_mul] at this
  linarith

/-- Distinct integers at least 2: the product of 1 - 1/p is at least 1/(|S|+1)
and the sum of 1/p is at most log(|S|+1). -/
lemma prod_sum_bounds (S : Finset ℕ) (h2 : ∀ p ∈ S, 2 ≤ p) :
    1/((S.card:ℝ)+1) ≤ ∏ p ∈ S, (1 - 1/(p:ℝ)) ∧
    ∑ p ∈ S, 1/(p:ℝ) ≤ Real.log ((S.card:ℝ)+1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have ha : a ∉ S := fun h => lt_irrefl a (lt a h)
    have ⟨P, L⟩ := ih (fun p hp => h2 p (mem_insert_of_mem hp))
    have a2 := h2 a (mem_insert_self a S)
    have sub : S ⊆ Icc 2 (a-1) := by
      intro p hp
      have := lt p hp; have := h2 p (mem_insert_of_mem hp)
      simp only [mem_Icc]; omega
    have cS := card_le_card sub
    rw [Nat.card_Icc] at cS
    have am : (S.card:ℝ) + 2 ≤ a := by
      have : S.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    push_cast
    have m0 : (0:ℝ) ≤ S.card := by positivity
    constructor
    · have : 1 - 1/((S.card:ℝ)+2) ≤ 1 - 1/(a:ℝ) := by
        gcongr
      have q : 1/((S.card:ℝ)+1+1) = (1 - 1/((S.card:ℝ)+2)) * (1/((S.card:ℝ)+1)) := by
        field_simp; ring
      rw [q]
      apply mul_le_mul this P (by positivity)
      have : (0:ℝ) < 1/(a:ℝ) := by positivity
      have : 1/(a:ℝ) ≤ 1/2 := by
        gcongr; exact_mod_cast a2
      linarith
    · have l := Real.one_sub_inv_le_log_of_pos (x := ((S.card:ℝ)+2)/((S.card:ℝ)+1)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity), inv_div] at l
      have : 1/(a:ℝ) ≤ 1/((S.card:ℝ)+2) := by gcongr
      have q : 1 - ((S.card:ℝ)+1)/((S.card:ℝ)+2) = 1/((S.card:ℝ)+2) := by
        field_simp; ring
      rw [q] at l
      have : (S.card:ℝ)+1+1 = (S.card:ℝ)+2 := by ring
      rw [this]
      linarith

end Collatz.SieveProof
