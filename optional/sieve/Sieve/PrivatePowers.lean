import Sieve.CycleSupport

namespace Collatz.Moving
open Finset

variable {x c N i j k : ℕ}

theorem gcd_selected (hc : c≤1) (hi : i ∈ selected c x N) (hj : j ∈ selected c x N)
    (ne : i≠j) : (value c x i).gcd (value c x j) ≤ 3^N := by
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨u,v⟩ := mem_filter.mp hj
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have := mem_range.mp u
    exact (window_gcd l b hc).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · have := mem_range.mp a
    rw [Nat.gcd_comm]
    exact (window_gcd l v hc).trans (Nat.pow_le_pow_right (by decide) (by omega))

def powerCost (N : ℕ) := 2^N * (3^N)^N

/-- Some prime power of this value occurs at no other selected position.
The prime itself can recur with a smaller exponent. -/
theorem unique_power (px : 0<x) (hc : c≤1) (high : powerCost N < value c x 0)
    (hi : i ∈ selected c x N) :
    ∃ p ∈ (value c x i).primeFactors, ∃ e>0, p^e ∣ value c x i ∧
      ∀ j ∈ selected c x N, j≠i → ¬p^e ∣ value c x j := by
  let S := (selected c x N).erase i
  let g := fun j => (value c x i).gcd (value c x j)
  have size : S.card ≤ N := by
    have a : (selected c x N).card ≤ N+1 :=
      (card_le_card (filter_subset _ _)).trans (card_range _).le
    rw [show S=(selected c x N).erase i by rfl,card_erase_of_mem hi]
    omega
  have large : (3^N)^N < value c x i := by
    have time : i≤N := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
    have h : value c x 0 ≤ 2^i*value c x i := by
      rw [affine]
      exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds x i))).trans
        (Nat.le_add_right ..)
    by_contra! e
    exact high.not_ge (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) time) e))
  have small : ∏ j ∈ S, g j ≤ (3^N)^N := by
    calc
      _ ≤ ∏ _j ∈ S, 3^N := by
        apply prod_le_prod
        intro j hj
        exact gcd_selected hc hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by positivity) size
  have pos : 0 < ∏ j ∈ S, g j := prod_pos fun _ _ =>
    Nat.gcd_pos_of_pos_left _ (value_pos c px i)
  have no : ¬value c x i ∣ ∏ j ∈ S, g j :=
    fun d => large.not_ge ((Nat.le_of_dvd pos d).trans small)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at no
  push Not at no
  obtain ⟨p,e,pp,dv,miss⟩ := no
  have pe : 0<e := by by_contra! h; simp [show e=0 by omega] at miss
  have dp : p ∣ value c x i :=
    (show p ∣ p^e by simpa using Nat.pow_dvd_pow p pe).trans dv
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨pp,dp,(value_pos c px i).ne'⟩,e,pe,dv,?_⟩
  intro j hj ne d
  exact miss ((Nat.dvd_gcd dv d).trans (dvd_prod_of_mem g (mem_erase.mpr ⟨ne,hj⟩)))

theorem prime_count (px : 0<x) (hc : c≤1) (high : powerCost N < value c x 0)
    (pk : 0<k) (span : run x k=x ∨ N<k) :
    (selected c x N).card ≤ (lap c x k).card := by
  classical
  choose! p hp e he dv avoid using fun i hi => unique_power px hc high (i:=i) hi
  apply card_le_card_of_injOn p
  · intro i hi
    apply mem_biUnion.mpr
    rcases span with cyc|len
    · have eq : run x i = run x (i%k) := by
        conv => lhs; arg 2; rw [← Nat.mod_add_div i k, Nat.add_comm]
        rw [run_add,run_cycle x k _ cyc]
      refine ⟨i%k,mem_range.mpr (Nat.mod_lt i pk),?_⟩
      have h := hp i hi
      unfold value at h ⊢
      rwa [eq] at h
    · have := mem_range.mp (mem_filter.mp hi).1
      exact ⟨i,mem_range.mpr (by omega),hp i hi⟩
  · intro i hi j hj eq
    by_contra ne
    rcases le_total (e i) (e j) with l|l
    · apply avoid i hi j hj (Ne.symm ne)
      rw [eq]
      exact (Nat.pow_dvd_pow _ l).trans (dv j hj)
    · apply avoid j hj i hi ne
      rw [← eq]
      exact (Nat.pow_dvd_pow _ l).trans (dv i hi)

theorem minimum_count {n : ℕ} (high : powerCost (2*n+1) < x)
    (pk : 0<k) (span : run x k=x ∨ 2*n+2≤k) (minimum : x≤run x (2*n+2)) :
    n+1 ≤ (lap 0 x k).card := by
  have px : 0<x := by omega
  have h := prime_count px (by decide : 0≤1)
    (show powerCost (2*n+1) < value 0 x 0 by simpa [value,run]) pk span
  rw [selected,odd_card] at h
  change odds x (2*n+2) ≤ (lap 0 x k).card at h
  have l : 2*n+2 ≤ 2*odds x (2*n+2) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ minimum).trans
      (cost_steps px _)) px
  omega

theorem shifted_count (px : 0<x) (high : powerCost N < 2*x+1)
    (pk : 0<k) (span : run x k=x ∨ N<k) :
    N+1 ≤ (lap 1 x k).card := by
  have h := prime_count px (by decide : 1≤1)
    (show powerCost N < value 1 x 0 from high) pk span
  simpa [selected,kick] using h

theorem escape_count (esc : Escapes x) (n L : ℕ) :
    ∃ t≥L, n+1 ≤ (lap 0 (run x t) (2*n+2)).card := by
  classical
  obtain ⟨T,ht⟩ := esc.eventually (powerCost (2*n+1) + 1)
  have ex : ∃ y, ∃ t≥max T L, run x t=y := ⟨_,max T L,le_rfl,rfl⟩
  obtain ⟨t,lt,e⟩ := Nat.find_spec ex
  refine ⟨t,by omega,minimum_count (ht t (by omega)) (by omega) (Or.inr le_rfl) ?_⟩
  rw [← run_add, e]
  exact Nat.find_min' ex ⟨_,by omega,rfl⟩

end Collatz.Moving
