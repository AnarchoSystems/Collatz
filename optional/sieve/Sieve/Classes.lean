import Sieve.General
import Collatz.Slots

/-! Hit counts inside a mixed-slot class (queue item F2, steps 1 and 3).

Within a class `bs` the correction is C(base) + Σ ε_j 2^(p_j) 3^(s_j)
(`Slots.correction_fill`). If the slots contain m disjoint runs of H+1
consecutive slots whose gaps satisfy 2^d + 3^e ≤ K, and q < 3^H, then the
number of fillings with C ≡ r (mod q) is within 2^n cos(π/K)^m of 2^n/q. -/
namespace Collatz.SieveProof
open Finset Slots

/-- The slot coefficient 2^p 3^s as an integer. -/
def coefZ (L : List (ℕ × ℕ)) (i : Fin L.length) : ℤ := 2^(L.get i).1 * 3^(L.get i).2

lemma dot_ofFn : ∀ (L : List (ℕ × ℕ)) (ε : Fin L.length → Bool),
    (dot (List.ofFn ε) L : ℤ) = ∑ i, ((ε i).toNat : ℤ) * coefZ L i
  | [], ε => by simp [dot]
  | ps :: L, ε => by
    show (dot (List.ofFn ε) (ps::L) : ℤ) = ∑ i : Fin (L.length+1), ((ε i).toNat : ℤ) * coefZ (ps::L) i
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    simp only [dot]
    have := dot_ofFn L (fun i => ε i.succ)
    push_cast
    rw [this]
    simp [coefZ]

lemma coefZ_getD (L : List (ℕ × ℕ)) (i : Fin L.length) :
    coefZ L i = 2^(L.getD i (0,0)).1 * 3^(L.getD i (0,0)).2 := by
  simp [coefZ]

/-- **Class hit bound.** -/
theorem class_hits (bs : List Blk) (q : ℕ) [NeZero q] (c2 : q.Coprime 2) (c3 : q.Coprime 3)
    (r : ℤ) {K m H : ℕ} (hK : 2 ≤ K) (start : ℕ → ℕ)
    (hrun : ∀ j < m, start j + H < (slots bs).length)
    (disj : ∀ j < m, ∀ j' < m, j < j' → start j + H < start j')
    (gap : ∀ j < m, ∀ i < H,
      2^(((slots bs).getD (start j+i+1) (0,0)).1 - ((slots bs).getD (start j+i) (0,0)).1) +
      3^(((slots bs).getD (start j+i) (0,0)).2 - ((slots bs).getD (start j+i+1) (0,0)).2) ≤ K)
    (big : q < 3^H) :
    |(#{ε : Fin (slots bs).length → Bool |
        (((Family.correction (fill bs (List.ofFn ε)) : ℤ) - r : ℤ) : ZMod q) = 0} : ℝ)
      - 2^(slots bs).length/q| ≤ 2^(slots bs).length * Real.cos (Real.pi/K)^m := by
  classical
  set L := slots bs with hL
  set n := L.length
  set P : ℕ → ℕ := fun k => (L.getD k (0,0)).1
  set S : ℕ → ℕ := fun k => (L.getD k (0,0)).2
  -- the count is a hitsZ count
  have cnt : #{ε : Fin n → Bool |
        (((Family.correction (fill bs (List.ofFn ε)) : ℤ) - r : ℤ) : ZMod q) = 0} =
      hitsZ q ((Family.correction (fill bs []) : ℤ) - r) (coefZ L) := by
    unfold hitsZ
    congr 1
    apply Finset.filter_congr
    intro ε _
    have h : ((Family.correction (fill bs (List.ofFn ε)) : ℤ) - r) =
        ((Family.correction (fill bs []) : ℤ) - r) + ∑ i, ((ε i).toNat : ℤ) * coefZ L i := by
      rw [correction_fill, ← hL]; push_cast; rw [dot_ofFn L ε]; ring
    rw [h]
  rw [cnt]
  apply hitsZ_close q _ _ hK
  intro f hf
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact Nat.zero_le _
  have n0 : 0 < n := by have := hrun 0 hm; omega
  let φ : ℕ → ℕ → Fin n := fun j i => ⟨(start j + i) % n, Nat.mod_lt _ n0⟩
  have φv : ∀ j < m, ∀ i ≤ H, (φ j i).val = start j + i := by
    intro j hj i hi; simp only [φ]; exact Nat.mod_eq_of_lt (by have := hrun j hj; omega)
  have stp : ∀ j < m, ∀ i < H, Step (L.getD (start j+i) (0,0)) (L.getD (start j+i+1) (0,0)) :=
    fun j hj i hi => steps_getD L _ (slots_chain bs) (by have := hrun j hj; omega)
  apply chains_large hK c3 (coefZ L) φ (fun j i => P (start j+i+1) - P (start j+i))
    (fun j i => S (start j+i) - S (start j+i+1))
  · intro j j' i i' hj hj' hi hi' h
    have e := congrArg Fin.val h
    rw [φv j hj i hi, φv j' hj' i' hi'] at e
    rcases lt_trichotomy j j' with c | c | c
    · have := disj j hj j' hj' c; omega
    · exact c
    · have := disj j' hj' j hj c; omega
  · intro j hj i hi
    obtain ⟨s1, s2, _⟩ := stp j hj i hi
    rw [coefZ_getD, coefZ_getD, φv j hj (i+1) hi, φv j hj i hi.le]
    simp only [P, S] at *
    rw [show start j + (i+1) = start j + i + 1 by omega]
    set p := (L.getD (start j+i) (0,0)).1
    set s := (L.getD (start j+i) (0,0)).2
    set p' := (L.getD (start j+i+1) (0,0)).1
    set s' := (L.getD (start j+i+1) (0,0)).2
    obtain ⟨d, hd⟩ : ∃ d, p' = p + d := ⟨p' - p, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, s = s' + e := ⟨s - s', by omega⟩
    rw [hd, he, show p + d - p = d by omega, show s' + e - s' = e by omega]
    ring
  · intro j hj i hi; exact gap j hj i hi
  · intro j hj
    rw [coefZ_getD]
    push_cast
    exact (IsUnit.pow _ ((ZMod.isUnit_iff_coprime 2 q).2 c2.symm)).mul
      (IsUnit.pow _ ((ZMod.isUnit_iff_coprime 3 q).2 c3.symm))
  · intro j hj
    have ge : H ≤ ∑ i ∈ range H, (S (start j+i) - S (start j+i+1)) := by
      calc H = ∑ _i ∈ range H, 1 := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum; intro i hi
          obtain ⟨_, s2, _⟩ := stp j hj i (Finset.mem_range.1 hi)
          simp only [S]; omega
    exact lt_of_lt_of_le big (Nat.pow_le_pow_right (by norm_num) ge)
  · exact hf

/-- The correction of a filling as a sum over slot indices. -/
lemma correction_sum (bs : List Blk) (ε : Fin (slots bs).length → Bool) :
    (Family.correction (fill bs (List.ofFn ε)) : ℤ) = Family.correction (fill bs []) +
      ∑ k ∈ range (slots bs).length,
        (if h : k < (slots bs).length then ((ε ⟨k,h⟩).toNat : ℤ) else 0) *
        (2^((slots bs).getD k (0,0)).1 * 3^((slots bs).getD k (0,0)).2) := by
  rw [correction_fill]; push_cast
  rw [dot_ofFn, ← Fin.sum_univ_eq_sum_range
    (fun k => (if h : k < (slots bs).length then ((ε ⟨k,h⟩).toNat : ℤ) else 0) *
      (2^((slots bs).getD k (0,0)).1 * 3^((slots bs).getD k (0,0)).2))]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coefZ_getD]; simp

/-- **Large primes in a class.** If the first l slots span less than p
(after removing the common factor 2^(p_0) 3^(s_(l−1))), then fixing the
other slots leaves at most one filling with p ∣ C. -/
theorem class_large (bs : List Blk) (p : ℕ) (c2 : p.Coprime 2) (c3 : p.Coprime 3) {l : ℕ}
    (hl : l ≤ (slots bs).length) (l0 : 0 < l)
    (span : ∑ k ∈ range l, 2^(((slots bs).getD k (0,0)).1 - ((slots bs).getD 0 (0,0)).1) *
        3^(((slots bs).getD k (0,0)).2 - ((slots bs).getD (l-1) (0,0)).2) < p) :
    #{ε : Fin (slots bs).length → Bool | p ∣ Family.correction (fill bs (List.ofFn ε))} ≤
      2^((slots bs).length - l) := by
  classical
  set P : ℕ → ℕ := fun k => ((slots bs).getD k (0,0)).1 with hP
  set S : ℕ → ℕ := fun k => ((slots bs).getD k (0,0)).2 with hS
  set n := (slots bs).length with hn
  let φ : (Fin n → Bool) → (Fin (n-l) → Bool) := fun ε j => ε ⟨l + j, by omega⟩
  calc #{ε : Fin n → Bool | p ∣ Family.correction (fill bs (List.ofFn ε))}
      ≤ #(univ : Finset (Fin (n-l) → Bool)) := by
        apply card_le_card_of_injOn φ (fun _ _ => mem_univ _)
        intro ε hε ε' hε' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε hε'
        let δ : ℕ → ℤ := fun k => (if h : k < n then ((ε ⟨k,h⟩).toNat : ℤ) else 0) -
          (if h : k < n then ((ε' ⟨k,h⟩).toNat : ℤ) else 0)
        have δz : ∀ k, l ≤ k → δ k = 0 := by
          intro k hk
          simp only [δ]
          split
          · next h =>
            have := congrFun e ⟨k - l, by omega⟩
            simp only [φ] at this
            have hk' : (⟨k, h⟩ : Fin n) = ⟨l + (k - l), by omega⟩ := Fin.ext (by simp; omega)
            rw [hk', this]; ring
          · ring
        -- the difference of corrections
        have diff : (Family.correction (fill bs (List.ofFn ε)) : ℤ) -
            Family.correction (fill bs (List.ofFn ε')) =
            ∑ k ∈ range l, δ k * (2^(P k) * 3^(S k)) := by
          rw [correction_sum, correction_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          rw [show range (slots bs).length = range (l + ((slots bs).length - l)) by
            rw [Nat.add_sub_cancel' hl], Finset.sum_range_add]
          rw [Finset.sum_eq_zero (s := range ((slots bs).length-l)) (fun k _ => by
            have := δz (l+k) (by omega); simp only [δ] at this
            rw [← sub_mul, this, zero_mul]), add_zero]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [δ, P, S]; ring
        have mono := fun k (hk : k < l) => steps_mono (slots bs) (slots_chain bs) 0 k (Nat.zero_le _) (by omega)
        have mono' := fun k (hk : k < l) => steps_mono (slots bs) (slots_chain bs) k (l-1) (by omega) (by omega)
        set F : ℤ := 2^(P 0) * 3^(S (l-1))
        set Δ : ℤ := ∑ k ∈ range l, δ k * (2^(P k - P 0) * 3^(S k - S (l-1)))
        have fac : ∑ k ∈ range l, δ k * (2^(P k) * 3^(S k)) = F * Δ := by
          simp only [F, Δ, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have h1 := (mono k (Finset.mem_range.1 hk)).1
          have h2 := (mono' k (Finset.mem_range.1 hk)).2
          simp only [P, S] at h1 h2 ⊢
          obtain ⟨u, hu⟩ : ∃ u, ((slots bs).getD k (0,0)).1 = ((slots bs).getD 0 (0,0)).1 + u := ⟨_, (Nat.add_sub_cancel' h1).symm⟩
          obtain ⟨v, hv⟩ : ∃ v, ((slots bs).getD k (0,0)).2 = ((slots bs).getD (l-1) (0,0)).2 + v := ⟨_, (Nat.add_sub_cancel' h2).symm⟩
          rw [hu, hv, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, pow_add, pow_add]; ring
        have pd : (p:ℤ) ∣ F * Δ := by
          rw [← fac, ← diff]
          exact dvd_sub (Int.natCast_dvd_natCast.2 hε) (Int.natCast_dvd_natCast.2 hε')
        have cop : IsCoprime (p:ℤ) F := by
          apply IsCoprime.mul_right
          · apply IsCoprime.pow_right; exact Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast c2)
          · apply IsCoprime.pow_right; exact Int.isCoprime_iff_gcd_eq_one.2 (by exact_mod_cast c3)
        have pΔ : (p:ℤ) ∣ Δ := cop.dvd_of_dvd_mul_left pd
        have bΔ : |Δ| < p := by
          calc |Δ| ≤ ∑ k ∈ range l, |δ k * (2^(P k - P 0) * 3^(S k - S (l-1)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ range l, ((2^(P k - P 0) * 3^(S k - S (l-1)) : ℕ) : ℤ) := by
                apply Finset.sum_le_sum; intro k _
                rw [abs_mul]
                have : |δ k| ≤ 1 := by
                  simp only [δ]; split
                  · rw [abs_le]; constructor <;>
                    cases ε ⟨k, by assumption⟩ <;> cases ε' ⟨k, by assumption⟩ <;> simp
                  · simp
                push_cast
                calc |δ k| * |(2:ℤ)^(P k - P 0) * 3^(S k - S (l-1))|
                    ≤ 1 * |(2:ℤ)^(P k - P 0) * 3^(S k - S (l-1))| :=
                      mul_le_mul_of_nonneg_right this (abs_nonneg _)
                  _ = _ := by rw [one_mul, abs_of_nonneg (by positivity)]
            _ < p := by exact_mod_cast span
        have Δ0 : Δ = 0 := Int.eq_zero_of_abs_lt_dvd pΔ bΔ
        have eqC : Family.correction (fill bs (List.ofFn ε)) =
            Family.correction (fill bs (List.ofFn ε')) := by
          have := diff; rw [fac, Δ0, mul_zero] at this
          exact_mod_cast sub_eq_zero.1 this
        exact List.ofFn_injective (correction_fill_inj bs _ _ (List.length_ofFn ..) (List.length_ofFn ..) eqC)
    _ = 2^(n-l) := by simp

end Collatz.SieveProof
