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

end Collatz.SieveProof
