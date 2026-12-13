import Sieve.Abstract
import Sieve.Classes

/-! The sieve inside one mixed-slot class (queue item F2, step 4 per class).
Counts fillings ε with g ∣ C(ε) and g·p ∤ C(ε) for all p ∈ S. -/
namespace Collatz.SieveProof
open Finset Slots

theorem class_sieve (bs : List Blk) (g l R : ℕ) (S : Finset ℕ) (g0 : 0 < g)
    (g2 : g.Coprime 2) (g3 : g.Coprime 3)
    (hS : ∀ p ∈ S, p.Prime ∧ p.Coprime 2 ∧ p.Coprime 3) (hR : Odd R)
    {K m H : ℕ} (hK : 2 ≤ K) (start : ℕ → ℕ)
    (hrun : ∀ j < m, start j + H < (slots bs).length)
    (disj : ∀ j < m, ∀ j' < m, j < j' → start j + H < start j')
    (gap : ∀ j < m, ∀ i < H,
      2^(((slots bs).getD (start j+i+1) (0,0)).1 - ((slots bs).getD (start j+i) (0,0)).1) +
      3^(((slots bs).getD (start j+i) (0,0)).2 - ((slots bs).getD (start j+i+1) (0,0)).2) ≤ K)
    (hH : g*(4^l)^R < 3^H)
    (hl : l ≤ (slots bs).length) (l0 : 0 < l)
    (span : ∑ k ∈ range l, 2^(((slots bs).getD k (0,0)).1 - ((slots bs).getD 0 (0,0)).1) *
        3^(((slots bs).getD k (0,0)).2 - ((slots bs).getD (l-1) (0,0)).2) < 4^l) :
    let Small := S.filter (· < 4^l)
    let m' := Small.card
    2^(slots bs).length/g * (1/((m':ℝ)+1) - Real.log ((m':ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m':ℝ)+1)^R * (2^(slots bs).length * Real.cos (Real.pi/K)^m)
      - S.card * 2^((slots bs).length - l) ≤
      #{ε : Fin (slots bs).length → Bool |
        g ∣ Family.correction (fill bs (List.ofFn ε)) ∧
        ∀ p ∈ S, ¬ g*p ∣ Family.correction (fill bs (List.ofFn ε))} := by
  intro Small m'
  apply core_abstract (fun ε => Family.correction (fill bs (List.ofFn ε))) g l R S g0
    (fun p hp => (hS p hp).1) hR _ _ (by positivity)
  · intro J hJS hJR
    have hp : ∀ p ∈ J, p.Prime ∧ p.Coprime 2 ∧ p.Coprime 3 := fun p h => hS p (mem_filter.1 (hJS h)).1
    have q2 : (g * ∏ p ∈ J, p).Coprime 2 :=
      (Nat.Coprime.mul_right g2.symm (Nat.Coprime.prod_left (fun p h => (hp p h).2.1)).symm).symm
    have q3 : (g * ∏ p ∈ J, p).Coprime 3 :=
      (Nat.Coprime.mul_right g3.symm (Nat.Coprime.prod_left (fun p h => (hp p h).2.2)).symm).symm
    have q0 : g * ∏ p ∈ J, p ≠ 0 :=
      Nat.mul_ne_zero g0.ne' (prod_ne_zero_iff.2 (fun p h => (hp p h).1.ne_zero))
    have : NeZero (g * ∏ p ∈ J, p) := ⟨q0⟩
    have big : g * ∏ p ∈ J, p < 3^H := by
      refine lt_of_le_of_lt ?_ hH
      gcongr
      calc ∏ p ∈ J, p ≤ (4^l)^J.card := prod_le_pow_card _ _ _ (fun p h => (mem_filter.1 (hJS h)).2.le)
        _ ≤ (4^l)^R := Nat.pow_le_pow_right (by positivity) hJR
    have := class_hits bs (g * ∏ p ∈ J, p) q2 q3 0 hK start hrun disj gap big
    have e : #{ε : Fin (slots bs).length → Bool |
        (((Family.correction (fill bs (List.ofFn ε)) : ℤ) - 0 : ℤ) : ZMod (g * ∏ p ∈ J, p)) = 0} =
        #{ε : Fin (slots bs).length → Bool |
          g * ∏ p ∈ J, p ∣ Family.correction (fill bs (List.ofFn ε))} := by
      congr 1; apply filter_congr; intro ε _
      rw [sub_zero, Int.cast_natCast]
      exact ZMod.natCast_eq_zero_iff _ _
    rw [e] at this
    push_cast at this
    exact this
  · intro p hp hpl
    have := class_large bs p (hS p hp).2.1 (hS p hp).2.2 hl l0 (lt_of_lt_of_le span hpl)
    exact_mod_cast this

end Collatz.SieveProof
