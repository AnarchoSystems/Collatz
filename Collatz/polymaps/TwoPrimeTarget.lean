/-!
# A two-prime register transition

The exponent of 3 records the control state and the first counter. The
exponent of 5 records the second counter. One multiplicative step consumes
and produces the specified counter units and inserts a factor of 2. A
halving step removes that factor.
-/

namespace Collatz.Polymaps.TwoPrimeTarget

def code (L q A B : Nat) : Nat := 3 ^ (q + L * A) * 5 ^ (L * B)

theorem code_pos (L q A B : Nat) : 0 < code L q A B :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem code_odd (L q A B : Nat) : code L q A B % 2 = 1 := by
  unfold code
  rw [Nat.mul_mod, Nat.pow_mod 3, Nat.pow_mod 5]
  simp

private theorem code_add (L q q' A A' B B' : Nat) :
    code L (q + q') (A + A') (B + B') = code L q A B * code L q' A' B' := by
  unfold code
  rw [Nat.mul_add, Nat.mul_add,
    show q + q' + (L * A + L * A') = (q + L * A) + (q' + L * A') by omega,
    Nat.pow_add 3 (q + L * A) (q' + L * A'), Nat.pow_add 5 (L * B) (L * B')]
  ac_rfl

private theorem code_factor (L q : Nat) {A B i j : Nat} (hi : i ≤ A) (hj : j ≤ B) :
    code L q A B = code L q i j * code L 0 (A - i) (B - j) := by
  rw [← code_add, Nat.add_zero, Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]

theorem denominator_dvd (L q : Nat) {A B i j : Nat} (hi : i ≤ A) (hj : j ≤ B) :
    code L q i j ∣ code L q A B :=
  ⟨code L 0 (A - i) (B - j), code_factor L q hi hj⟩

/-- Multiply by the transition numerator and divide by its denominator. -/
theorem transition_mul_div (L q q' u v : Nat) {A B i j : Nat} (hi : i ≤ A) (hj : j ≤ B) :
    2 * code L q' u v * code L q A B / code L q i j =
      2 * code L q' (A - i + u) (B - j + v) := by
  have hnew : code L 0 (A - i) (B - j) * code L q' u v =
      code L q' (A - i + u) (B - j + v) := by
    rw [← code_add, Nat.zero_add]
  have hmul : 2 * code L q' u v * code L q A B =
      code L q i j * (2 * code L q' (A - i + u) (B - j + v)) := by
    rw [code_factor L q hi hj, ← hnew]
    ac_rfl
  rw [hmul, Nat.mul_div_cancel_left _ (code_pos L q i j)]

/-- The forced halving returns the next odd register code. -/
theorem transition_halving (L q q' u v : Nat) {A B i j : Nat} (hi : i ≤ A) (hj : j ≤ B) :
    (2 * code L q' u v * code L q A B / code L q i j) / 2 =
      code L q' (A - i + u) (B - j + v) := by
  rw [transition_mul_div L q q' u v hi hj, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- Divisibility by a divisor of the modulus holds throughout a residue class. -/
theorem dvd_of_same_residue {D M x y : Nat} (hD : D ∣ M)
    (hx : D ∣ x) (hxy : x % M = y % M) : D ∣ y := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_mod_of_dvd y hD, ← hxy, Nat.mod_mod_of_dvd x hD]
  exact Nat.mod_eq_zero_of_dvd hx

private theorem pow_mul_mod_one {a L M : Nat} (h : a ^ L % M = 1) (k : Nat) :
    a ^ (L * k) % M = 1 % M := by
  rw [Nat.pow_mul, Nat.pow_mod, h, Nat.one_pow]

/-- Modulo a modulus where both counter bases have period L, only the control state contributes. -/
theorem code_mod_state {L M : Nat} (h3 : 3 ^ L % M = 1) (h5 : 5 ^ L % M = 1)
    (q A B : Nat) : code L q A B % M = 3 ^ q % M := by
  unfold code
  rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_mod (3 ^ q), Nat.mul_mod (3 ^ (L * A)),
    pow_mul_mod_one h3, pow_mul_mod_one h5]
  simp only [← Nat.mul_mod, Nat.mul_one]

/-- State recovery from a branch modulus containing the state modulus. -/
theorem state_eq_of_same_residue {L M N q q' A B A' B' : Nat}
    (hMN : M ∣ N) (h3 : 3 ^ L % M = 1) (h5 : 5 ^ L % M = 1)
    (hstate : ∀ s t : Nat, s < L → t < L → 3 ^ s % M = 3 ^ t % M → s = t)
    (hq : q < L) (hq' : q' < L) (h : code L q A B % N = code L q' A' B' % N) :
    q = q' := by
  apply hstate q q' hq hq'
  have hs : code L q A B % N % M = code L q' A' B' % N % M := by rw [h]
  rw [Nat.mod_mod_of_dvd _ hMN, Nat.mod_mod_of_dvd _ hMN,
    code_mod_state h3 h5, code_mod_state h3 h5] at hs
  exact hs

end Collatz.Polymaps.TwoPrimeTarget
