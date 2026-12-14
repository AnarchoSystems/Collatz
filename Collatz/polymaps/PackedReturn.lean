/-!
# An affine half-step with packed control

A payload `z` and canonical control `r` fit in the integer `K*z+r`.
The packed affine identity applies to each exact division by two.
An independent residue update modulo an odd integer has a unique
output residue.
-/

namespace Collatz.Polymaps.PackedReturn

def pack (K z r : Int) : Int := K * z + r

theorem packed_update {K z z' r r' a b : Int} (h : 2 * z' = a * z + b) :
    2 * pack K z' r' = a * pack K z r + (K * b + 2 * r' - a * r) := by
  unfold pack
  calc
    2 * (K * z' + r') = K * (2 * z') + 2 * r' := by
      rw [Int.mul_add, Int.mul_left_comm 2 K]
    _ = _ := by
      rw [h, Int.mul_add K, Int.mul_add a, Int.mul_left_comm K a]
      omega

theorem packed_strip {K z z' r r' : Int} (h : 2 * z' = z) :
    2 * pack K z' r' = pack K z r + (2 * r' - r) := by
  simpa using packed_update (K := K) (r := r) (r' := r') (a := 1) (b := 0) (by simpa using h)

theorem cancel_two_mod_odd {m x y : Int} (hm : m % 2 = 1)
    (h : (2 * x) % m = (2 * y) % m) : x % m = y % m := by
  have hg : Int.gcd m 2 = 1 := by
    have hd := Int.dvd_sub (Int.gcd_dvd_left m 2)
      (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right m 2) (c := m / 2))
    rw [show m - 2 * (m / 2) = 1 by omega] at hd
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd)
  have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  rw [← Int.mul_sub] at hd
  have hd' : m ∣ x - y := by simpa [hg] using Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd')

theorem residue_update_unique {m a b r r' r'' : Int} (hm : m % 2 = 1)
    (h' : (2 * r') % m = (a * r + b) % m) (h'' : (2 * r'') % m = (a * r + b) % m) :
    r' % m = r'' % m :=
  cancel_two_mod_odd hm (h'.trans h''.symm)

theorem decode_pack {K z r : Int} (hr : 0 ≤ r) (hrK : r < K) :
    pack K z r / K = z ∧ pack K z r % K = r :=
  (Int.ediv_emod_unique (by omega : 0 < K)).2 ⟨by rw [pack, Int.add_comm], hr, hrK⟩

theorem pack_injective {K z z' r r' : Int} (hr : 0 ≤ r) (hrK : r < K)
    (hr' : 0 ≤ r') (hr'K : r' < K) (h : pack K z r = pack K z' r') : z = z' ∧ r = r' := by
  have hleft := decode_pack (z := z) hr hrK
  have hright := decode_pack (z := z') hr' hr'K
  rw [h] at hleft
  exact ⟨hleft.1.symm.trans hright.1, hleft.2.symm.trans hright.2⟩

/-- Modulo a multiple of the packing base, the canonical control is unchanged
and the payload is reduced modulo the corresponding factor. -/
theorem packed_mod {K U z r : Int} (hU : 0 < U) (hr : 0 ≤ r) (hrK : r < K) :
    pack K z r % (K * U) = pack K (z % U) r := by
  have hK : 0 < K := by omega
  have hz0 := Int.emod_nonneg z (Int.ne_of_gt hU)
  have hzU := Int.emod_lt_of_pos z hU
  have hlo : 0 ≤ pack K (z % U) r :=
    Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt hK) hz0) hr
  have hhi : pack K (z % U) r < K * U := by
    have hmul := Int.mul_le_mul_of_nonneg_left (show z % U + 1 ≤ U by omega) (Int.le_of_lt hK)
    rw [Int.mul_add, Int.mul_one] at hmul
    unfold pack
    omega
  have hrep : pack K z r = pack K (z % U) r + (K * U) * (z / U) := by
    calc
      pack K z r = pack K (z % U + U * (z / U)) r := by rw [Int.emod_add_mul_ediv]
      _ = _ := by
        simp only [pack, Int.mul_add]
        ac_rfl
  rw [hrep, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]

theorem decode_payload_mod {K U z r : Int} (hU : 0 < U) (hr : 0 ≤ r) (hrK : r < K) :
    (pack K z r % (K * U)) / K = z % U := by
  rw [packed_mod hU hr hrK, (decode_pack hr hrK).1]

end Collatz.Polymaps.PackedReturn
