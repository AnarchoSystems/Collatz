import Mathlib
import Collatz.Core

/-! Explicit steering by Cauchy–Davenport (obstructions/HORIZON.md, lead H1).

Call y *ready* if y ≡ 2 (mod 3). A steered inverse step from a ready y
takes z = (2·4^e·y − 1)/3, which maps to 4^e·y in one shortcut step and
then to y in 2e halvings. Exactly one class e₀ mod 3 makes z ready again,
and every e = e₀ + 3s works, since 64 ≡ 1 (mod 9).

Modulo a prime q, with H = ⟨64⟩ and 4 ∈ H, the residues reached after
k steered steps contain a translate of a sum of k nonzero dilates of H,
so Cauchy–Davenport gives at least min(q, k(|H|−1)+1) of them.

Main results:
* `Collatz.Steer.every_class`: for prime q ≥ 5 with 4 ∈ ⟨64⟩ mod q and a
  ready m prime to q, every residue class mod q contains a ready ancestor
  z of m with run z t = m and t ≤ K·(6n−1), whenever q ≤ K·(n−1)+1,
  where n = orderOf (64 : ZMod q).
* `Collatz.Steer.uniform_time_prime`: the explicit form of
  `Progressions.uniform_time` for such a prime modulus d = q. -/

namespace Collatz.Steer

/-! ### The steered inverse step on ℕ -/

theorem run_four_pow (y e : ℕ) : run (4^e*y) (2*e) = y := by
  induction e with
  | zero => simp [run]
  | succ e ih =>
    have h : run (4^(e+1)*y) 2 = 4^e*y := by
      rw [show 4^(e+1)*y = 4*(4^e*y) by ring]
      generalize 4^e*y = w
      have h1 : step (4*w) = 2*w := by
        unfold step; split <;> omega
      have h2 : step (2*w) = w := by
        unfold step; split <;> omega
      simp only [run, h1, h2]
    rw [show 2*(e+1) = 2 + 2*e by ring, run_add, h, ih]

/-- The readiness condition for the exponent e: 2·4^e·y ≡ 7 (mod 9). -/
theorem back_step (y e : ℕ) (h : 2*4^e*y % 9 = 7) :
    3*((2*4^e*y - 1)/3) + 1 = 2*4^e*y ∧ (2*4^e*y - 1)/3 % 3 = 2 ∧
      0 < (2*4^e*y - 1)/3 ∧ run ((2*4^e*y - 1)/3) (2*e+1) = y := by
  have key := run_four_pow y e
  rw [show 2*4^e*y = 2*(4^e*y) by ring] at *
  generalize 4^e*y = w at *
  have hs : step ((2*w - 1)/3) = w := by
    unfold step; split <;> omega
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [show 2*e+1 = 1 + 2*e by ring, run_add]
  simp only [run, hs]
  exact key

theorem ready_exp (y : ℕ) (hy : y % 3 = 2) : ∃ e₀ < 3, 2*4^e₀*y % 9 = 7 := by
  have : y % 9 = 2 ∨ y % 9 = 5 ∨ y % 9 = 8 := by omega
  rcases this with h|h|h
  · exact ⟨1, by norm_num, by omega⟩
  · exact ⟨2, by norm_num, by omega⟩
  · exact ⟨0, by norm_num, by omega⟩

theorem exp_shift (y e₀ s : ℕ) (h : 2*4^e₀*y % 9 = 7) : 2*4^(e₀+3*s)*y % 9 = 7 := by
  have h64 : 4^(3*s) % 9 = 1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have : 2*4^(e₀+3*s)*y = (2*4^e₀*y) * 4^(3*s) := by rw [pow_add]; ring
  rw [this, Nat.mul_mod, h, h64]


/-! ### The subgroup H = ⟨64⟩ of (ℤ/q)ˣ as a finset -/

open Pointwise

variable {q : ℕ} [hq : Fact q.Prime]

/-- H = {64^s : s < ord_q(64)}. -/
noncomputable def H (q : ℕ) : Finset (ZMod q) :=
  (Finset.range (orderOf (64 : ZMod q))).image (fun s => (64 : ZMod q)^s)

theorem order_pos (h64 : (64 : ZMod q) ≠ 0) : 0 < orderOf (64 : ZMod q) :=
  orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1, by have := hq.out.two_le; omega, ZMod.pow_card_sub_one_eq_one h64⟩)

theorem pow_mem (h64 : (64 : ZMod q) ≠ 0) (k : ℕ) : (64 : ZMod q)^k ∈ H q := by
  unfold H
  rw [Finset.mem_image]
  exact ⟨k % orderOf (64 : ZMod q), Finset.mem_range.mpr (Nat.mod_lt _ (order_pos h64)),
    pow_mod_orderOf _ _⟩

theorem card_H : (H q).card = orderOf (64 : ZMod q) := by
  unfold H
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  exact pow_injOn_Iio_orderOf (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) e

theorem mem_H {x : ZMod q} (hx : x ∈ H q) : ∃ s < orderOf (64 : ZMod q), (64 : ZMod q)^s = x := by
  unfold H at hx
  obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hx
  exact ⟨s, Finset.mem_range.mp hs, e⟩

theorem mul_mem_H (h64 : (64 : ZMod q) ≠ 0) {x y : ZMod q} (hx : x ∈ H q) (hy : y ∈ H q) :
    x*y ∈ H q := by
  obtain ⟨a, -, rfl⟩ := mem_H hx
  obtain ⟨b, -, rfl⟩ := mem_H hy
  rw [← pow_add]; exact pow_mem h64 _

theorem inv_H (h64 : (64 : ZMod q) ≠ 0) {x : ZMod q} (hx : x ∈ H q) :
    ∃ y ∈ H q, y*x = 1 := by
  obtain ⟨a, ha, rfl⟩ := mem_H hx
  refine ⟨64^(orderOf (64 : ZMod q) - a), pow_mem h64 _, ?_⟩
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ha), pow_orderOf_eq_one]

theorem ne_zero_H (h64 : (64 : ZMod q) ≠ 0) {x : ZMod q} (hx : x ∈ H q) : x ≠ 0 := by
  obtain ⟨y, -, e⟩ := inv_H h64 hx
  intro h0; rw [h0, mul_zero] at e; exact zero_ne_one e

/-- If 4 ∈ H, every coset 4^e₀·H is H, with an exponent s below the order. -/
theorem coset (h64 : (64 : ZMod q) ≠ 0) (h4 : ∃ a, (64 : ZMod q)^a = 4) (e₀ : ℕ)
    {x : ZMod q} (hx : x ∈ H q) :
    ∃ s < orderOf (64 : ZMod q), (4 : ZMod q)^e₀ * 64^s = x := by
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb, rfl⟩ := mem_H hx
  set n := orderOf (64 : ZMod q)
  have npos : 0 < n := order_pos h64
  set c := a*e₀
  refine ⟨(b + n*c - c) % n, Nat.mod_lt _ npos, ?_⟩
  have hc : c ≤ n*c := Nat.le_mul_of_pos_left c npos
  rw [← ha, ← pow_mul, ← pow_add, ← pow_mod_orderOf, Nat.add_mod_mod,
    show c + (b + n*c - c) = b + n*c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-! ### Steered levels -/

/-- Every residue d ∈ D, shifted by β, holds a ready ancestor of m within k·(6n−1) steps. -/
def Good (q m k : ℕ) (D : Finset (ZMod q)) (β : ZMod q) : Prop :=
  ∀ d ∈ D, ∃ z t : ℕ, (z : ZMod q) = d + β ∧ z % 3 = 2 ∧
    t ≤ k*(6*orderOf (64 : ZMod q) - 1) ∧ run z t = m

theorem level (h3 : (3 : ZMod q) ≠ 0) (h64 : (64 : ZMod q) ≠ 0)
    (h4 : ∃ a, (64 : ZMod q)^a = 4) (m : ℕ) (hm : m % 3 = 2) (hmq : (m : ZMod q) ≠ 0)
    (k : ℕ) :
    ∃ D β, β ≠ 0 ∧ (∀ h ∈ H q, ∀ d ∈ D, h*d ∈ D) ∧
      min q (k*((H q).card - 1) + 1) ≤ D.card ∧ Good q m k D β := by
  induction k with
  | zero =>
    refine ⟨{0}, m, hmq, fun h _ d hd => ?_, ?_, ?_⟩
    · rw [Finset.mem_singleton] at hd ⊢; rw [hd, mul_zero]
    · simp
    · unfold Good; intro d hd
      rw [Finset.mem_singleton] at hd
      exact ⟨m, 0, by rw [hd, zero_add], hm, Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨D, β, hβ, inv, card, good⟩ := ih
    have npos : 0 < orderOf (64 : ZMod q) := order_pos h64
    let B := (H q).image (β * ·)
    let D' := (D + B).image (fun x => 2*3⁻¹*x)
    have h2 : (2 : ZMod q) ≠ 0 := by
      intro e; apply h64; rw [show (64 : ZMod q) = 2*32 by norm_num, e, zero_mul]
    have c23 : (2 : ZMod q)*3⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero h3)
    refine ⟨D', -3⁻¹, neg_ne_zero.mpr (inv_ne_zero h3), ?_, ?_, ?_⟩
    · -- invariance
      intro h hh x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d, hd, b, hb, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨h*d + β*(h*h₁), Finset.mem_add.mpr
        ⟨h*d, inv h hh d hd, β*(h*h₁), Finset.mem_image.mpr ⟨h*h₁, mul_mem_H h64 hh hh₁, rfl⟩, rfl⟩, ?_⟩
      ring
    · -- Cauchy–Davenport
      have cB : B.card = (H q).card :=
        Finset.card_image_of_injective _ (mul_right_injective₀ hβ)
      have cD' : D'.card = (D + B).card :=
        Finset.card_image_of_injective _ (mul_right_injective₀ c23)
      have Hne : (H q).Nonempty := ⟨1, by simpa using pow_mem h64 0⟩
      have Dne : D.Nonempty := by
        rw [← Finset.card_pos]
        have := hq.out.two_le
        omega
      have cd : min q (D.card + B.card - 1) ≤ (D + B).card :=
        ZMod.cauchy_davenport hq.out Dne (Hne.image _)
      rw [cB] at cd
      rw [cD']
      have hH : 1 ≤ (H q).card := Finset.card_pos.mpr Hne
      have e : (k+1)*((H q).card - 1) = k*((H q).card - 1) + ((H q).card - 1) := by ring
      rw [e]
      omega
    · -- the steered step
      unfold Good; intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d, hd, b, hb, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨h', hh', e'⟩ := inv_H h64 hh₁
      obtain ⟨y, t, ey, ry, ty, run_y⟩ := good (h'*d) (inv h' hh' d hd)
      obtain ⟨e₀, he₀, me₀⟩ := ready_exp y ry
      obtain ⟨s, hs, es⟩ := coset h64 h4 e₀ hh₁
      have me := exp_shift y e₀ s me₀
      obtain ⟨eq3, rz, -, run_z⟩ := back_step y (e₀+3*s) me
      refine ⟨(2*4^(e₀+3*s)*y - 1)/3, 2*(e₀+3*s)+1 + t, ?_, rz, ?_, ?_⟩
      · generalize hZ : (2*4^(e₀+3*s)*y - 1)/3 = Z at eq3
        have c := congrArg (fun r : ℕ => (r : ZMod q)) eq3
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at c
        have p4 : (4 : ZMod q)^(e₀+3*s) = h₁ := by
          rw [pow_add, pow_mul, ← es]; norm_num
        rw [ey, p4] at c
        have : (Z : ZMod q) = 3⁻¹ * (2*(h₁*(h'*d + β)) - 1) := by
          rw [← mul_assoc 2, ← c]; field_simp; ring
        rw [this]
        have hd' : h₁*(h'*d) = d := by rw [← mul_assoc, mul_comm h₁ h', e', one_mul]
        rw [mul_add, hd']
        field_simp; ring
      · have e : (k+1)*(6*orderOf (64 : ZMod q)-1) =
            k*(6*orderOf (64 : ZMod q)-1) + (6*orderOf (64 : ZMod q)-1) := by ring
        rw [e]; omega
      · rw [run_add, run_z, run_y]


/-- If ⌈(q−1)/(|H|−1)⌉ ≤ K, every residue class mod q holds a ready ancestor
of m within K·(6n−1) steps, where n = |H| = ord_q(64). -/
theorem every_class (h3 : (3 : ZMod q) ≠ 0) (h64 : (64 : ZMod q) ≠ 0)
    (h4 : ∃ a, (64 : ZMod q)^a = 4) (m : ℕ) (hm : m % 3 = 2) (hmq : (m : ZMod q) ≠ 0)
    (K : ℕ) (hK : q ≤ K*(orderOf (64 : ZMod q) - 1) + 1) (c : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q) = c ∧ z % 3 = 2 ∧
      t ≤ K*(6*orderOf (64 : ZMod q) - 1) ∧ run z t = m := by
  obtain ⟨D, β, -, -, card, good⟩ := level h3 h64 h4 m hm hmq K
  rw [card_H] at card
  have hD : D = Finset.univ := Finset.eq_univ_of_card D (by
    rw [ZMod.card]; exact le_antisymm (by simpa using D.card_le_univ) (by omega))
  obtain ⟨z, t, e, r, ht, hr⟩ := good (c - β) (by rw [hD]; exact Finset.mem_univ _)
  exact ⟨z, t, by rw [e, sub_add_cancel], r, ht, hr⟩

theorem cast_ne_zero (h5 : 5 ≤ q) (i j : ℕ) : ((2^i*3^j : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hqa
  rcases (Nat.Prime.dvd_mul hq.out).mp hqa with h|h
  · have := Nat.le_of_dvd (by norm_num) (hq.out.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by norm_num) (hq.out.dvd_of_dvd_pow h); omega

theorem small_ne_zero (h5 : 5 ≤ q) :
    (3 : ZMod q) ≠ 0 ∧ (4 : ZMod q) ≠ 0 ∧ (64 : ZMod q) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using cast_ne_zero h5 0 1
  · simpa using cast_ne_zero h5 2 0
  · simpa using cast_ne_zero h5 6 0

theorem two_le_order (h5 : 5 ≤ q) (h4 : ∃ a, (64 : ZMod q)^a = 4) :
    2 ≤ orderOf (64 : ZMod q) := by
  obtain ⟨h3, -, h64⟩ := small_ne_zero (q := q) h5
  have := order_pos h64
  by_contra h
  have h1 : orderOf (64 : ZMod q) = 1 := by omega
  rw [orderOf_eq_one_iff] at h1
  obtain ⟨a, ha⟩ := h4
  rw [h1, one_pow] at ha
  apply h3
  linear_combination -ha

/-- The explicit time bound: ⌈(q−1)/(n−1)⌉·(6n−1) + 6 for the target,
plus 2·ord_q(4)·x to lift the ancestor above x. -/
noncomputable def bound (q x : ℕ) : ℕ :=
  2*orderOf (4 : ZMod q)*x +
    ((q-2)/(orderOf (64 : ZMod q) - 1) + 1)*(6*orderOf (64 : ZMod q) - 1) + 6

/-- Explicit `Progressions.uniform_time` for a prime modulus q ≥ 5 with
4 ∈ ⟨64⟩ mod q (equivalently 3 ∤ ord_q(4)). -/
theorem uniform_time_prime (h5 : 5 ≤ q) (h4 : ∃ a, (64 : ZMod q)^a = 4)
    (x m : ℕ) (hm : m % 3 ≠ 0) :
    ∃ j t, t ≤ bound q x ∧ run (x + q*j) t = m := by
  obtain ⟨h3, h4', h64⟩ := small_ne_zero (q := q) h5
  -- a ready predecessor m₁ of m
  obtain ⟨m₁, t₁, r₁, ht₁, run₁⟩ : ∃ m₁ t₁ : ℕ, m₁ % 3 = 2 ∧ t₁ ≤ 1 ∧ run m₁ t₁ = m := by
    by_cases h : m % 3 = 2
    · exact ⟨m, 0, h, by omega, rfl⟩
    · refine ⟨2*m, 1, by omega, le_refl _, ?_⟩
      simp only [run, step]; split <;> omega
  -- a ready predecessor m₂ prime to q
  obtain ⟨m₂, t₂, r₂, q₂, ht₂, run₂⟩ : ∃ m₂ t₂ : ℕ, m₂ % 3 = 2 ∧ (m₂ : ZMod q) ≠ 0 ∧
      t₂ ≤ 5 ∧ run m₂ t₂ = m₁ := by
    by_cases h : (m₁ : ZMod q) = 0
    · obtain ⟨e₀, he₀, me₀⟩ := ready_exp m₁ r₁
      obtain ⟨eq3, rz, -, run_z⟩ := back_step m₁ e₀ me₀
      refine ⟨_, _, rz, ?_, by omega, run_z⟩
      intro hz
      have c := congrArg (fun r : ℕ => (r : ZMod q)) eq3
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
        hz, h] at c
      simp at c
    · exact ⟨m₁, 0, r₁, h, by omega, rfl⟩
  -- an ancestor in the class of x
  have n2 := two_le_order h5 h4
  set n := orderOf (64 : ZMod q)
  have hK : q ≤ ((q-2)/(n-1) + 1)*(n-1) + 1 := by
    have := Nat.div_add_mod (q-2) (n-1)
    have := Nat.mod_lt (q-2) (show 0 < n-1 by omega)
    have e : ((q-2)/(n-1) + 1)*(n-1) = (n-1)*((q-2)/(n-1)) + (n-1) := by ring
    rw [e]; omega
  obtain ⟨z, t, ez, rz, ht, runz⟩ := every_class h3 h64 h4 m₂ r₂ q₂ _ hK (x : ZMod q)
  -- lift it above x without changing the class
  set o := orderOf (4 : ZMod q)
  have opos : 0 < o := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨q-1, by omega, ZMod.pow_card_sub_one_eq_one h4'⟩)
  set z' := 4^(o*x)*z
  have ez' : (z' : ZMod q) = x := by
    simp only [z', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_mul, pow_orderOf_eq_one, one_pow, one_mul, ez]
  have big : x ≤ z' := by
    have a : x < 4^x := Nat.lt_pow_self (by norm_num)
    have b : 4^x ≤ 4^(o*x) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left x opos)
    have c : 1 ≤ z := by omega
    calc x ≤ 4^(o*x) := by omega
      _ = 4^(o*x)*1 := (mul_one _).symm
      _ ≤ z' := Nat.mul_le_mul_left _ c
  have dvd : q ∣ z' - x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    ((ZMod.natCast_eq_natCast_iff' z' x q).mp ez'))
  refine ⟨(z' - x)/q, 2*(o*x) + t + t₂ + t₁, ?_, ?_⟩
  · show 2*(o*x) + t + t₂ + t₁ ≤ 2*o*x + ((q-2)/(n-1) + 1)*(6*n-1) + 6
    have : t ≤ ((q-2)/(n-1) + 1)*(6*n-1) := ht
    have e : 2*o*x = 2*(o*x) := by ring
    omega
  · rw [Nat.mul_div_cancel' dvd, Nat.add_sub_cancel' big, run_add, run_add, run_add,
      run_four_pow, runz, run₂, run₁]


/-- The same statement in the shape of `Progressions.uniform_time`. -/
theorem uniform_time_explicit (h5 : 5 ≤ q) (h4 : ∃ a, (64 : ZMod q)^a = 4) (x : ℕ) :
    ∃ T, T = bound q x ∧ ∀ m : ℕ, m % 3 ≠ 0 → ∃ j t, t ≤ T ∧ run (x + q*j) t = m :=
  ⟨_, rfl, uniform_time_prime h5 h4 x⟩

/-- Non-vacuity: q = 5 satisfies the hypotheses (64 ≡ 4 mod 5). -/
theorem five : ∀ x m : ℕ, m % 3 ≠ 0 → ∃ j t, t ≤ bound 5 x ∧ run (x + 5*j) t = m :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  uniform_time_prime (le_refl 5) ⟨1, by rfl⟩

end Collatz.Steer
