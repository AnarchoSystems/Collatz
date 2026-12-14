/-!
# A single residue class above both prime-power cutoffs

Every odd multiple of a divisor `d` has residue `d` modulo `2 * d`.
When `d = p^a * q^b`, this applies whenever both counter exponents meet
their cutoffs. The odd-step multiplier is fixed on that class. For an
exact quotient with odd denominator, the numerator determines the
powers of two dividing the output.
-/

universe u

namespace Collatz.Polymaps.ParityStrips

theorem mod_eq_of_odd_of_dvd {d x : Nat} (hx : x % 2 = 1) (hd : d ∣ x) :
    x % (2 * d) = d := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k % 2 = 1 := by
    by_cases hz : k % 2 = 0
    · rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod] at hx
      contradiction
    · omega
  rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hk, Nat.mul_one]

theorem two_power_product_mod {p q a b i j w : Nat} (hi : a ≤ i) (hj : b ≤ j)
    (hx : (p ^ i * q ^ j * w) % 2 = 1) :
    (p ^ i * q ^ j * w) % (2 * (p ^ a * q ^ b)) = p ^ a * q ^ b := by
  exact mod_eq_of_odd_of_dvd hx
    (Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul (Nat.pow_dvd_pow p hi) (Nat.pow_dvd_pow q hj)) w)

/-- Every table, including a table of numerator and denominator pairs, selects its entry at `d`. -/
theorem multiplier_eq {α : Type u} (table : Nat → α) {d x : Nat}
    (hx : x % 2 = 1) (hd : d ∣ x) : table (x % (2 * d)) = table d :=
  congrArg table (mod_eq_of_odd_of_dvd hx hd)

private theorem two_pow_dvd_mul_iff {x y : Nat} (hx : x % 2 = 1) (e : Nat) :
    2 ^ e ∣ x * y ↔ 2 ^ e ∣ y := by
  have hg : Nat.gcd 2 x = 1 := by
    rw [Nat.gcd_rec 2 x, hx, Nat.gcd_one_left]
  have hpow := Nat.gcd_pow_left_of_gcd_eq_one (k := e) hg
  simpa only [hpow, Nat.one_mul] using
    (Nat.dvd_gcd_mul_iff_dvd_mul (k := 2 ^ e) (n := x) (m := y)).symm

/-- For a positive numerator, the number of forced halvings equals its
binary valuation. The divisibility equivalence also holds for zero. -/
theorem odd_step_two_pow_dvd_iff (num den : Nat → Nat) {d x e : Nat}
    (hx : x % 2 = 1) (hd : d ∣ x) (hb : den d % 2 = 1)
    (hexact : den d ∣ num d * x) :
    2 ^ e ∣ num (x % (2 * d)) * x / den (x % (2 * d)) ↔ 2 ^ e ∣ num d := by
  rw [mod_eq_of_odd_of_dvd hx hd]
  calc
    2 ^ e ∣ num d * x / den d ↔ 2 ^ e ∣ den d * (num d * x / den d) :=
      (two_pow_dvd_mul_iff hb e).symm
    _ ↔ 2 ^ e ∣ num d * x := by rw [Nat.mul_div_cancel' hexact]
    _ ↔ 2 ^ e ∣ num d := by rw [Nat.mul_comm (num d) x, two_pow_dvd_mul_iff hx e]

end Collatz.Polymaps.ParityStrips
