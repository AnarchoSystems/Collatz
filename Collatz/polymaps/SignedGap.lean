/-!
# A dyadic gap bound for signed odd corrections

A word of positive gaps and signed odd corrections acts on an integer
residual by repeated updates `r ↦ 2^g * r - c`. Every updated residual
is odd. Its nonzero absolute value absorbs the additive correction in
the triangle inequality and gives a product bound for the whole word.
-/

namespace Collatz.Polymaps.SignedGap

def step (r : Int) (g : Nat) (c : Int) : Int := (2 : Int) ^ g * r - c

def residual (a : Int) : List (Nat × Int) → Int
  | [] => a
  | p :: word => residual (step a p.1 p.2) word

def Admissible (word : List (Nat × Int)) : Prop :=
  ∀ p ∈ word, 0 < p.1 ∧ p.2 % 2 = 1

def totalGap (word : List (Nat × Int)) : Nat := (word.map Prod.fst).sum

def correctionProduct (word : List (Nat × Int)) : Nat :=
  (word.map fun p => 1 + p.2.natAbs).prod

theorem step_odd (r : Int) {g : Nat} {c : Int} (hg : 0 < g) (hc : c % 2 = 1) :
    step r g c % 2 = 1 := by
  cases g with
  | zero => omega
  | succ g =>
    unfold step
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ g) 2, Int.mul_assoc]
    omega

theorem step_ne_zero (r : Int) {g : Nat} {c : Int} (hg : 0 < g) (hc : c % 2 = 1) :
    step r g c ≠ 0 := by
  have ho := step_odd r hg hc
  omega

theorem step_bound (r : Int) {g : Nat} {c : Int} (hg : 0 < g) (hc : c % 2 = 1) :
    2 ^ g * r.natAbs ≤ (1 + c.natAbs) * (step r g c).natAbs := by
  have hpos := Int.natAbs_pos.mpr (step_ne_zero r hg hc)
  calc
    2 ^ g * r.natAbs = ((2 : Int) ^ g * r).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    _ = (step r g c + c).natAbs := by rw [step, Int.sub_add_cancel]
    _ ≤ (step r g c).natAbs + c.natAbs := Int.natAbs_add_le _ _
    _ ≤ (1 + c.natAbs) * (step r g c).natAbs := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hpos) _

theorem residual_odd (a : Int) {word : List (Nat × Int)}
    (h : Admissible word) (hne : word ≠ []) : residual a word % 2 = 1 := by
  induction word generalizing a with
  | nil => exact False.elim (hne rfl)
  | cons p tail ih =>
    have hp := h p (List.mem_cons_self ..)
    rw [residual]
    by_cases htail : tail = []
    · subst tail
      exact step_odd a hp.1 hp.2
    · exact ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)) htail

theorem residual_ne_zero (a : Int) {word : List (Nat × Int)}
    (h : Admissible word) (hne : word ≠ []) : residual a word ≠ 0 := by
  have ho := residual_odd a h hne
  omega

theorem gap_bound (a : Int) {word : List (Nat × Int)} (h : Admissible word) :
    2 ^ totalGap word * a.natAbs ≤ correctionProduct word * (residual a word).natAbs := by
  induction word generalizing a with
  | nil => simp [totalGap, correctionProduct, residual]
  | cons p tail ih =>
    have hp := h p (List.mem_cons_self ..)
    have htail : Admissible tail := fun q hq => h q (List.mem_cons_of_mem _ hq)
    change 2 ^ (p.1 + totalGap tail) * a.natAbs ≤
      ((1 + p.2.natAbs) * correctionProduct tail) * (residual (step a p.1 p.2) tail).natAbs
    calc
      2 ^ (p.1 + totalGap tail) * a.natAbs =
          2 ^ totalGap tail * (2 ^ p.1 * a.natAbs) := by
        rw [Nat.pow_add]
        ac_rfl
      _ ≤ 2 ^ totalGap tail * ((1 + p.2.natAbs) * (step a p.1 p.2).natAbs) :=
        Nat.mul_le_mul_left _ (step_bound a hp.1 hp.2)
      _ = (1 + p.2.natAbs) * (2 ^ totalGap tail * (step a p.1 p.2).natAbs) := by ac_rfl
      _ ≤ (1 + p.2.natAbs) * (correctionProduct tail * (residual (step a p.1 p.2) tail).natAbs) :=
        Nat.mul_le_mul_left _ (ih _ htail)
      _ = _ := by rw [Nat.mul_assoc]

private theorem correction_product_le_pow {C : Nat} {word : List (Nat × Int)}
    (hC : ∀ p ∈ word, p.2.natAbs ≤ C) : correctionProduct word ≤ (1 + C) ^ word.length := by
  induction word with
  | nil => exact Nat.le_refl _
  | cons p tail ih =>
    change (1 + p.2.natAbs) * correctionProduct tail ≤ (1 + C) ^ (tail.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((1 + C) ^ tail.length)]
    exact Nat.mul_le_mul (Nat.add_le_add_left (hC p (List.mem_cons_self ..)) 1)
      (ih (fun q hq => hC q (List.mem_cons_of_mem _ hq)))

theorem gap_bound_uniform (a : Int) {C : Nat} {word : List (Nat × Int)}
    (h : Admissible word) (hC : ∀ p ∈ word, p.2.natAbs ≤ C) :
    2 ^ totalGap word * a.natAbs ≤ (1 + C) ^ word.length * (residual a word).natAbs :=
  Nat.le_trans (gap_bound a h) (Nat.mul_le_mul_right _ (correction_product_le_pow hC))

end Collatz.Polymaps.SignedGap
