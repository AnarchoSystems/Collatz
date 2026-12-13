import Sieve.Fourier

/-! Section 4 of Collatz/A5.md, large primes: once 4^l ≤ p, the last
n - l pair choices determine the first l modulo p. -/
namespace Collatz.SieveProof
open Finset

lemma value_append (v w : List Bool) :
    PairSums.value (v ++ w) = 3^w.length * PairSums.value v + 4^v.length * PairSums.value w := by
  induction v with
  | nil => simp [PairSums.value]
  | cons b v ih =>
    simp only [List.cons_append, PairSums.value, List.length_append, ih, List.length_cons, pow_succ,
      pow_add]
    ring

lemma value_ofFn (n : ℕ) (ε : Fin n → Bool) : PairSums.value (List.ofFn ε) = pairSum n ε := by
  induction n with
  | zero => simp [PairSums.value, pairSum]
  | succ n ih =>
    rw [List.ofFn_succ, PairSums.value, List.length_ofFn, ih, pairSum, pairSum, Fin.sum_univ_succ,
      mul_sum]
    congr 1
    · simp [coef]
    · apply sum_congr rfl
      intro i _
      simp only [coef, Fin.val_succ, pow_succ]
      rw [show n + 1 - 1 - (i.val + 1) = n - 1 - i.val by omega]
      ring

lemma large_count (p U A n l : ℕ) (cU : p.Coprime U) (c3 : p.Coprime 3) (size : 4^l ≤ p)
    (hl : l ≤ n) :
    #{ε : Fin n → Bool | p ∣ A + U*pairSum n ε} ≤ 2^(n-l) := by
  let φ : (Fin n → Bool) → (Fin (n-l) → Bool) := fun ε j => ε ⟨l + j, by omega⟩
  calc #{ε : Fin n → Bool | p ∣ A + U*pairSum n ε}
      ≤ #(univ : Finset (Fin (n-l) → Bool)) := by
        apply card_le_card_of_injOn φ (fun _ _ => mem_univ _)
        intro ε hε ε' hε' e
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hε hε'
        have dr : (List.ofFn ε).drop l = (List.ofFn ε').drop l := by
          apply List.ext_getElem (by simp)
          intro j h1 h2
          simp only [List.getElem_drop, List.getElem_ofFn]
          have := congrFun e ⟨j, by simp at h1; omega⟩
          simpa [φ] using this
        have split (δ : Fin n → Bool) : A + U*pairSum n δ =
            (U*3^(n-l)) * PairSums.value ((List.ofFn δ).take l) +
              (A + U*4^l*PairSums.value ((List.ofFn δ).drop l)) := by
          rw [← value_ofFn, ← List.take_append_drop l (List.ofFn δ), value_append]
          simp only [List.take_append_drop, List.length_drop, List.length_take, List.length_ofFn,
            min_eq_left hl]
          ring
        have tk : (List.ofFn ε).take l = (List.ofFn ε').take l := by
          apply PairSums.one_assignment (p := p)
            (A := A + U*4^l*PairSums.value ((List.ofFn ε).drop l)) (U := U*3^(n-l))
          · exact Nat.Coprime.mul_right cU (Nat.Coprime.pow_right _ c3)
          · simp [min_eq_left hl]
          · simpa [min_eq_left hl] using size
          · unfold Progressions.EqMod
            rw [← split, dr, ← split, Nat.mod_eq_zero_of_dvd hε, Nat.mod_eq_zero_of_dvd hε']
        have : List.ofFn ε = List.ofFn ε' := by
          rw [← List.take_append_drop l (List.ofFn ε), tk, dr, List.take_append_drop]
        exact List.ofFn_injective this
    _ = 2^(n-l) := by simp

end Collatz.SieveProof
