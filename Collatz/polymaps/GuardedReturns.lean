/-!
# Lifting a guarded odd return

A rational tag with odd denominator specifies the exact power of two
for an affine branch. A matching integer input inherits that power
and carries its error forward. Congruence guards modulo odd integers
also survive the division.
-/

namespace Collatz.Polymaps.GuardedReturns

private theorem gcd_two_of_odd {q : Int} (hq : q % 2 = 1) : Int.gcd 2 q = 1 := by
  have hd := Int.dvd_sub (Int.gcd_dvd_right 2 q)
    (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left 2 q) (c := q / 2))
  rw [show q - 2 * (q / 2) = 1 by omega] at hd
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)

private theorem two_pow_mul_even (d : Int) {k : Nat} (hk : 0 < k) :
    ((2 : Int) ^ k * d) % 2 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Int.pow_succ', Int.mul_assoc]
    omega

private theorem odd_mul_iff {q x : Int} (hq : q % 2 = 1) :
    (q * x) % 2 = 1 ↔ x % 2 = 1 := by
  rw [Int.mul_emod, hq, Int.one_mul, Int.emod_emod]

theorem lifted_input_odd {q z x d : Int} {e k : Nat} (hq : q % 2 = 1)
    (hz : z % 2 = 1) (hk : 0 < k) (hx : q * x - z = (2 : Int) ^ (e + k) * d) :
    x % 2 = 1 := by
  have hdiv := two_pow_mul_even d (show 0 < e + k by omega)
  apply (odd_mul_iff hq).mp
  omega

theorem lifted_return {q z z' a b x d : Int} {e k : Nat} (hq : q % 2 = 1)
    (hz' : z' % 2 = 1) (hk : 0 < k) (htag : a * z + b * q = (2 : Int) ^ e * z')
    (hx : q * x - z = (2 : Int) ^ (e + k) * d) :
    ∃ y : Int, a * x + b = (2 : Int) ^ e * y ∧
      y % 2 = 1 ∧ q * y - z' = (2 : Int) ^ k * a * d := by
  have hmul : q * (a * x + b) = (2 : Int) ^ e * (z' + (2 : Int) ^ k * a * d) := by
    calc
      q * (a * x + b) = a * (q * x - z) + (a * z + b * q) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_comm b q, Int.mul_left_comm q a]
        omega
      _ = _ := by
        rw [hx, htag, Int.pow_add, Int.mul_add]
        ac_rfl
  have hd : (2 : Int) ^ e ∣ q * (a * x + b) := ⟨_, hmul⟩
  have hg : Int.gcd ((2 : Int) ^ e) q = 1 := Int.gcd_pow_left_of_gcd_eq_one (gcd_two_of_odd hq)
  obtain ⟨y, hy⟩ : (2 : Int) ^ e ∣ a * x + b := by
    simpa [hg] using Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  have hqy : q * y = z' + (2 : Int) ^ k * a * d := by
    apply Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero (m := e) (by decide : (2 : Int) ≠ 0))
    rw [Int.mul_left_comm ((2 : Int) ^ e) q y, ← hy, hmul]
  refine ⟨y, hy, (odd_mul_iff hq).mp ?_, by omega⟩
  have heven := two_pow_mul_even (a * d) hk
  rw [hqy, Int.mul_assoc ((2 : Int) ^ k) a d, Int.add_emod, hz', heven]
  decide

theorem cancel_two_pow_mod {m u v : Int} {e : Nat} (hm : m % 2 = 1)
    (h : ((2 : Int) ^ e * u) % m = ((2 : Int) ^ e * v) % m) : u % m = v % m := by
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rw [← Int.mul_sub] at hd
  have hg : Int.gcd m ((2 : Int) ^ e) = 1 := by
    rw [Int.gcd_comm]
    exact Int.gcd_pow_left_of_gcd_eq_one (gcd_two_of_odd hm)
  have hd' : m ∣ u - v := by simpa [hg] using Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd')

/-- An exact affine step transports a residue guard that satisfies the branch congruence. -/
theorem guard_preserved {m a b x y c c' : Int} {e : Nat} (hm : m % 2 = 1)
    (hguard : x % m = c % m) (hstep : a * x + b = (2 : Int) ^ e * y)
    (hbranch : ((2 : Int) ^ e * c') % m = (a * c + b) % m) : y % m = c' % m := by
  apply cancel_two_pow_mod hm
  rw [← hstep, hbranch]
  apply Int.add_emod_eq_add_emod_right
  rw [Int.mul_emod, hguard, ← Int.mul_emod]

end Collatz.Polymaps.GuardedReturns
