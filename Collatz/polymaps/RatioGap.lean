/-!
# A gap bound for signed sums of powers of two

The smallest exponent factors out of a nonempty sum with an odd
quotient. When the smallest term is removed, its absolute value is
at most `C` times the absolute value of the full sum. Repeating this
comparison bounds the largest power of two in terms of the full sum.
-/

namespace Collatz.Polymaps.RatioGap

def signedSum : List (Nat × Int) → Int
  | [] => 0
  | (s, c) :: tail => c * (2 : Int) ^ s + signedSum tail

/-- A nonempty list of strictly increasing exponents with odd coefficients
of absolute value at most `C`, indexed by its first and last exponents. -/
inductive Admissible (C : Nat) : Nat → Nat → List (Nat × Int) → Prop where
  | single {s : Nat} {c : Int} (odd : c % 2 = 1) (bound : c.natAbs ≤ C) :
      Admissible C s s [(s, c)]
  | cons {s next last : Nat} {c : Int} {tail : List (Nat × Int)}
      (lt : s < next) (odd : c % 2 = 1) (bound : c.natAbs ≤ C)
      (rest : Admissible C next last tail) : Admissible C s last ((s, c) :: tail)

theorem odd_factor {C first last : Nat} {word : List (Nat × Int)}
    (h : Admissible C first last word) :
    ∃ z : Int, signedSum word = (2 : Int) ^ first * z ∧ z % 2 = 1 := by
  induction h with
  | @single s c ho _ =>
    exact ⟨c, by simp only [signedSum, Int.add_zero, Int.mul_comm], ho⟩
  | @cons s next last c tail hlt ho _ _ ih =>
    obtain ⟨z, hz, _⟩ := ih
    have hpow : (2 : Int) ^ next = (2 : Int) ^ s * (2 : Int) ^ (next - s) := by
      rw [← Int.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    refine ⟨c + (2 : Int) ^ (next - s) * z, ?_, ?_⟩
    · rw [signedSum, hz, hpow, Int.mul_add]
      ac_rfl
    · rw [show next - s = (next - s - 1) + 1 by omega, Int.pow_succ,
        Int.mul_comm ((2 : Int) ^ (next - s - 1)) 2, Int.mul_assoc]
      omega

theorem first_power_le_natAbs {C first last : Nat} {word : List (Nat × Int)}
    (h : Admissible C first last word) : 2 ^ first ≤ (signedSum word).natAbs := by
  obtain ⟨z, hz, ho⟩ := odd_factor h
  rw [hz, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (by omega))

theorem signed_sum_ne_zero {C first last : Nat} {word : List (Nat × Int)}
    (h : Admissible C first last word) : signedSum word ≠ 0 := by
  apply Int.natAbs_pos.mp
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos first) (first_power_le_natAbs h)

private theorem length_pos {C first last : Nat} {word : List (Nat × Int)}
    (h : Admissible C first last word) : 0 < word.length := by
  cases h <;> simp

private theorem remove_first_bound {C s last : Nat} {c : Int} {tail : List (Nat × Int)}
    (h : Admissible C s last ((s, c) :: tail)) (hc : c.natAbs ≤ C) :
    (signedSum tail).natAbs ≤ (1 + C) * (signedSum ((s, c) :: tail)).natAbs := by
  calc
    (signedSum tail).natAbs =
        (signedSum ((s, c) :: tail) - c * (2 : Int) ^ s).natAbs := by
      rw [signedSum, Int.add_comm (c * (2 : Int) ^ s), Int.add_sub_cancel]
    _ ≤ (signedSum ((s, c) :: tail)).natAbs + (c * (2 : Int) ^ s).natAbs :=
      Int.natAbs_sub_le _ _
    _ = (signedSum ((s, c) :: tail)).natAbs + c.natAbs * 2 ^ s := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    _ ≤ (signedSum ((s, c) :: tail)).natAbs + C * (signedSum ((s, c) :: tail)).natAbs :=
      Nat.add_le_add_left (Nat.mul_le_mul hc (first_power_le_natAbs h)) _
    _ = (1 + C) * (signedSum ((s, c) :: tail)).natAbs := by rw [Nat.add_mul, Nat.one_mul]

theorem gap_bound {C first last : Nat} {word : List (Nat × Int)}
    (h : Admissible C first last word) :
    2 ^ last ≤ (1 + C) ^ (word.length - 1) * (signedSum word).natAbs := by
  induction h with
  | single ho hc =>
    simpa using first_power_le_natAbs (Admissible.single ho hc)
  | @cons s next last c tail hlt ho hc htail ih =>
    have hlen := length_pos htail
    have hlen' : (tail.length - 1).succ = ((s, c) :: tail).length - 1 := by
      simp only [Nat.succ_eq_add_one, List.length_cons, Nat.add_sub_cancel]
      omega
    calc
      2 ^ last ≤ (1 + C) ^ (tail.length - 1) * (signedSum tail).natAbs := ih
      _ ≤ (1 + C) ^ (tail.length - 1) * ((1 + C) * (signedSum ((s, c) :: tail)).natAbs) :=
        Nat.mul_le_mul_left _ (remove_first_bound (Admissible.cons hlt ho hc htail) hc)
      _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_succ, hlen']

end Collatz.Polymaps.RatioGap
