import Mathlib
import Sieve.Steer

/-! The H1 level hypothesis at the natural 3-adic level (backlog R4).

`Steer.uniform_time_level` assumes 4^(3^i) ∈ ⟨4^(3^(i+1))⟩ mod q. At
i = v₃(ord_q 4) this holds in every monoid, without cyclicity: write
ord(g) = 3^i·n with 3 ∤ n and pick a with 3a ≡ 1 (mod n); then
(g^(3^(i+1)))^a = g^(3^i·(3a)) = g^(3^i). The second hypothesis,
4^(3^i) ≠ 1, holds exactly when n ≥ 2, i.e. when ord_q(4) is not a
power of 3.

Main results:
* `Collatz.Steer.level_mem`: the monoid fact above.
* `Collatz.Steer.uniform_time_v3`: explicit `uniform_time` for every
  prime q ≥ 5 whose ord_q(4) is not a power of 3, at level
  v₃(ord_q 4), with no hypothesis on subgroup membership.
-/

namespace Collatz.Steer

/-- In any monoid, if ord(g) = 3^i·n with n prime to 3, then
g^(3^i) is a power of g^(3^(i+1)). -/
theorem level_mem {M : Type*} [Monoid M] (g : M) (i n : ℕ)
    (ho : orderOf g = 3^i*n) (hn : Nat.Coprime 3 n) :
    ∃ a, (g^(3^(i+1)))^a = g^(3^i) := by
  -- a with 3a ≡ 1 (mod n)
  obtain ⟨a, ha⟩ : ∃ a, 3*a % n = 1 % n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn
    · refine ⟨(((3 : ZMod n)⁻¹).val), ?_⟩
      have : NeZero n := ⟨h.ne'⟩
      have hu : IsUnit (3 : ZMod n) := (ZMod.isUnit_iff_coprime 3 n).mpr hn
      have : ((3 * ((3 : ZMod n)⁻¹).val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hu]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this
  refine ⟨a, ?_⟩
  rw [← pow_mul, ← pow_mod_orderOf, ho, pow_succ, mul_assoc,
    Nat.mul_mod_mul_left, ha, ← Nat.mul_mod_mul_left, mul_one, ← ho, pow_mod_orderOf]

/-- The 3-adic split of a positive order, with v₃ as `factorization 3`. -/
theorem split3 {o : ℕ} (ho : 0 < o) :
    o = 3^(o.factorization 3) * (o / 3^(o.factorization 3)) ∧
      Nat.Coprime 3 (o / 3^(o.factorization 3)) :=
  ⟨(Nat.mul_div_cancel' (Nat.ordProj_dvd o 3)).symm,
    Nat.coprime_ordCompl (by norm_num) ho.ne'⟩

variable {q : ℕ} [hq : Fact q.Prime]

/-- Explicit `Progressions.uniform_time` for every prime q ≥ 5 such that
ord_q(4) is not a power of 3, at the level i = v₃(ord_q 4). -/
theorem uniform_time_v3 (h5 : 5 ≤ q)
    (hnot : ∀ k, orderOf (4 : ZMod q) ≠ 3^k) (x m : ℕ) (hm : m % 3 ≠ 0) :
    ∃ j t, t ≤ bound q ((orderOf (4 : ZMod q)).factorization 3) x ∧
      run (x + q*j) t = m := by
  set o := orderOf (4 : ZMod q)
  obtain ⟨-, -, h4⟩ := small_ne_zero (q := q) h5 1
  rw [pow_one] at h4
  have opos : 0 < o := order_pos h4
  set i := o.factorization 3
  obtain ⟨ho, hn⟩ := split3 opos
  refine uniform_time_level h5 i ?_ ?_ x m hm
  · exact level_mem (4 : ZMod q) i _ ho hn
  · intro h1
    have hdvd : o ∣ 3^i := orderOf_dvd_of_pow_eq_one h1
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hdvd
    exact hnot k hk

theorem order13 : orderOf (4 : ZMod 13) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun k hk hk0 => ?_⟩
  interval_cases k <;> decide

/-- Non-vacuity: q = 13 (ord 6, level 1) via the general theorem. -/
theorem thirteen_v3 (x m : ℕ) (hm : m % 3 ≠ 0) :
    ∃ j t, t ≤ bound 13 ((orderOf (4 : ZMod 13)).factorization 3) x ∧
      run (x + 13*j) t = m := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine uniform_time_v3 (by norm_num) ?_ x m hm
  intro k hk
  rw [order13] at hk
  rcases k with _ | _ | _ | k
  · norm_num at hk
  · norm_num at hk
  · norm_num at hk
  · have : 27 ≤ 3^(k+3) := by
      calc 27 = 3^3 := by norm_num
        _ ≤ 3^(k+3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end Collatz.Steer
