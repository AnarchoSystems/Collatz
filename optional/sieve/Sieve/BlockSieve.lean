import Sieve.ClassSieve

/-! The sieve for block classes (queue item F2). The word is a fixed head y
followed by N blocks; block j is a mixed slot followed by a chunk x_j of c
free bits. Gaps are exactly c+2 positions and at most c+1 ones, so
K = 2^(c+2) + 3^(c+1) works for every class, and runs of H+1 consecutive
slots are disjoint by construction. -/
namespace Collatz.SieveProof
open Finset Slots

/-- Fixed head followed by the blocks. -/
def blockCls (y : List Bool) (xs : List (List Bool)) : List Blk := y.map Blk.bit ++ cls xs

lemma slots_block (y : List Bool) (xs : List (List Bool)) :
    slots (blockCls y xs) = (slots (cls xs)).map (fun ps => (ps.1 + y.length, ps.2)) :=
  slots_bits y (cls xs)

lemma length_slots_block (y : List Bool) (xs : List (List Bool)) :
    (slots (blockCls y xs)).length = xs.length := by
  rw [slots_block, List.length_map, length_slots_cls]

lemma block_getD (c : ℕ) (xs : List (List Bool)) (hc : ∀ x ∈ xs, x.length = c) (y : List Bool)
    (j : ℕ) (hj : j < xs.length) :
    (slots (blockCls y xs)).getD j (0,0) =
      (j*(c+2) + y.length, Family.count (xs.getD j []) + ones (cls (xs.drop (j+1)))) := by
  rw [slots_block, getD_map_lt _ _ _ (by rw [length_slots_cls]; exact hj),
    slots_cls_getD c xs hc j hj]

lemma count_chunk (c : ℕ) (xs : List (List Bool)) (hc : ∀ x ∈ xs, x.length = c) (j : ℕ)
    (hj : j < xs.length) : Family.count (xs.getD j []) ≤ c := by
  have : xs.getD j [] ∈ xs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
  exact (Combined.count_le _).trans (le_of_eq (hc _ this))

theorem block_sieve (y : List Bool) (xs : List (List Bool)) (c g l R H : ℕ) (S : Finset ℕ)
    (hc : ∀ x ∈ xs, x.length = c) (g0 : 0 < g) (g2 : g.Coprime 2) (g3 : g.Coprime 3)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 2 ∧ p.Coprime 3) (hR : Odd R)
    (hH : g*(l*6^(l*(c+2))+1)^R < 3^H) (hl : l ≤ xs.length) (l0 : 0 < l) :
    let n := (slots (blockCls y xs)).length
    let Small := S.filter (· < l*6^(l*(c+2))+1)
    let m' := Small.card
    2^n/g * (1/((m':ℝ)+1) - Real.log ((m':ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m':ℝ)+1)^R * (2^n * Real.cos (Real.pi/(2^(c+2)+3^(c+1) : ℕ))^(n/(H+1)))
      - S.card * 2^(n - l) ≤
      #{ε : Fin n → Bool |
        g ∣ Family.correction (fill (blockCls y xs) (List.ofFn ε)) ∧
        ∀ p ∈ S, ¬ g*p ∣ Family.correction (fill (blockCls y xs) (List.ofFn ε))} := by
  intro n Small m'
  have hn : n = xs.length := length_slots_block y xs
  have hn' : n = (slots (blockCls y xs)).length := rfl
  have hK : 2 ≤ 2^(c+2)+3^(c+1) := by
    have := Nat.one_le_two_pow (n := c+2); have := Nat.one_le_pow (c+1) 3 (by norm_num); omega
  apply class_sieve (blockCls y xs) g (l*6^(l*(c+2))+1) l R S g0 g2 g3 hS hR (K := 2^(c+2)+3^(c+1))
    (m := n/(H+1)) (H := H) hK (fun j => j*(H+1))
  · intro j hj
    have : (j+1)*(H+1) ≤ n := Nat.mul_le_of_le_div (H+1) (j+1) n hj
    rw [Nat.succ_mul] at this; omega
  · intro j _ j' _ hjj
    have : (j+1)*(H+1) ≤ j'*(H+1) := Nat.mul_le_mul_right (H+1) hjj
    rw [Nat.succ_mul] at this; omega
  · intro j hj i hi
    have hk : j*(H+1)+i+1 < xs.length := by
      have : (j+1)*(H+1) ≤ n := Nat.mul_le_of_le_div (H+1) (j+1) n hj
      rw [Nat.succ_mul] at this; omega
    rw [block_getD c xs hc y _ hk, block_getD c xs hc y _ (by omega)]
    have e := ones_cls_drop xs (j*(H+1)+i+1) hk
    have cx := count_chunk c xs hc (j*(H+1)+i) (by omega)
    simp only
    rw [show (j*(H+1)+i+1)*(c+2) + y.length - ((j*(H+1)+i)*(c+2) + y.length) = c+2 by
      rw [Nat.succ_mul]; omega]
    apply Nat.add_le_add_left
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  · exact hH
  · omega
  · exact l0
  · -- span of the first l slots
    set L := l*(c+2)
    have term : ∀ k ∈ range l,
        2^(((slots (blockCls y xs)).getD k (0,0)).1 - ((slots (blockCls y xs)).getD 0 (0,0)).1) *
        3^(((slots (blockCls y xs)).getD k (0,0)).2 - ((slots (blockCls y xs)).getD (l-1) (0,0)).2)
          ≤ 6^L := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [block_getD c xs hc y k (by omega), block_getD c xs hc y 0 (by omega),
        block_getD c xs hc y (l-1) (by omega)]
      simp only
      have d1 := ones_cls_drop_le c xs hc (k+1) (l-1-k) (by omega)
      rw [show k+1+(l-1-k) = l-1+1 by omega] at d1
      have cx := count_chunk c xs hc k (by omega)
      have m1 : (l-1-k)*(c+1) ≤ (l-1)*(c+1) := Nat.mul_le_mul_right _ (by omega)
      have m2 : (l-1)*(c+1) + c + 1 ≤ L := by
        obtain ⟨l', rfl⟩ : ∃ l', l = l'+1 := ⟨l-1, by omega⟩
        simp only [L, Nat.add_sub_cancel]
        have : (l'+1)*(c+1) ≤ (l'+1)*(c+2) := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.succ_mul] at this; omega
      have m3 : k*(c+2) ≤ L := Nat.mul_le_mul_right _ (by omega)
      calc 2^(k*(c+2) + y.length - (0*(c+2) + y.length)) *
            3^(Family.count (xs.getD k []) + ones (cls (xs.drop (k+1))) -
              (Family.count (xs.getD (l-1) []) + ones (cls (xs.drop (l-1+1)))))
          ≤ 2^L * 3^L := by
            apply Nat.mul_le_mul
            · apply Nat.pow_le_pow_right (by norm_num); omega
            · apply Nat.pow_le_pow_right (by norm_num); omega
        _ = 6^L := by rw [← Nat.mul_pow]
    calc _ ≤ ∑ _k ∈ range l, 6^L := Finset.sum_le_sum term
      _ = l*6^L := by simp
      _ < l*6^L+1 := Nat.lt_succ_self _

end Collatz.SieveProof
