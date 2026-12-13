import Mathlib
import Collatz.Core

/-! Explicit steering by Cauchy–Davenport (obstructions/HORIZON.md, lead H1).

Fix a 3-adic level i and call y *i-ready* if y ≡ −1 (mod 3^(i+1)); for
i = 0 this is the usual y ≡ 2 (mod 3). A steered inverse step from y takes

    z = (2·4^e·y − 1)/3,   e = 3^i·r + 3^(i+1)·s,   r < 3,

which maps to 4^e·y in one shortcut step and then to y in 2e halvings.
One 3-adic lift (`lift`) picks r so that z is i-ready again, and every s
works, because 4^(3^(i+1)) ≡ 1 (mod 3^(i+2)).

Modulo a prime q put g = 4^(3^(i+1)), K = ⟨g⟩ and n = |K| = ord_q(g). If
4^(3^i) ∈ K, the multiplier 4^e runs through all of K as s < n varies,
whatever r is. The residues reached after k steered steps then contain a
translate of a sum of k nonzero dilates of K, and Cauchy–Davenport gives
at least min(q, k(n−1)+1) of them. Each steered step costs at most
2·3^(i+1)·n − 1 shortcut steps.

For i = v₃(ord_q 4) the hypothesis 4^(3^i) ∈ ⟨4^(3^(i+1))⟩ holds, and
n ≥ 2 unless ord_q(4) is a power of 3 (checked as `uniform_time_v3` in
SteerLevel.lean; for q < 400 the exceptions are 7, 19, 73, 163). Lean instances: i = 0 covers all q with
3 ∤ ord_q(4) (`uniform_time_prime`), and `thirteen` checks i = 1, q = 13.

Main results:
* `Collatz.Steer.level`: the Cauchy–Davenport induction.
* `Collatz.Steer.every_class`: every class mod q holds an i-ready
  ancestor of an i-ready m prime to q within K·(2·3^(i+1)·n − 1) steps.
* `Collatz.Steer.uniform_time_level`: explicit `Progressions.uniform_time`
  for d = q; `uniform_time_prime` is the case i = 0. -/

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

/-- The steered step: if 4^e·y ≡ −1 (mod 3^(i+2)), then z = (2·4^e·y − 1)/3
is i-ready and reaches y in 2e+1 steps. -/
theorem back_step (i y e : ℕ) (h : (4^e*y + 1) % 3^(i+2) = 0) :
    3*((2*4^e*y - 1)/3) + 1 = 2*4^e*y ∧ ((2*4^e*y - 1)/3 + 1) % 3^(i+1) = 0 ∧
      run ((2*4^e*y - 1)/3) (2*e+1) = y := by
  have key := run_four_pow y e
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  rw [show 3^(i+2) = 3*3^(i+1) by ring] at hc
  rw [show 2*4^e*y = 2*(4^e*y) by ring]
  generalize 4^e*y = w at *
  generalize 3^(i+1) = P at *
  have hz : (2*w - 1)/3 = 2*(P*c) - 1 := by
    rw [Nat.mul_assoc] at hc; omega
  have hs : step ((2*w - 1)/3) = w := by
    unfold step; rw [Nat.mul_assoc] at hc; split <;> omega
  refine ⟨by rw [Nat.mul_assoc] at hc; omega, ?_, ?_⟩
  · have cpos : 0 < P*c := by rw [Nat.mul_assoc] at hc; omega
    rw [hz, Nat.sub_add_cancel (by omega), show 2*(P*c) = P*(2*c) by ring]; simp
  · rw [show 2*e+1 = 1 + 2*e by ring, run_add]
    simp only [run, hs]
    exact key

theorem four_pow_three_pow (i : ℕ) : ∃ w, 4^(3^i) = 1 + 3^(i+1)*w ∧ w % 3 = 1 := by
  induction i with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ i ih =>
    obtain ⟨w, hw, h3⟩ := ih
    refine ⟨w + 3^(i+1)*w^2 + 3^(2*i+1)*w^3, ?_, ?_⟩
    · rw [pow_succ 3 i, pow_mul, hw]; ring
    · have a : 3^(i+1)*w^2 % 3 = 0 := by
        rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_comm]
      have b : 3^(2*i+1)*w^3 % 3 = 0 := by
        rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_comm]
      omega

/-- One 3-adic lift: if X ≡ −1 (mod 3^(i+1)), then for some r < 3,
4^(3^i·r)·X ≡ −1 (mod 3^(i+2)). -/
theorem lift (i X : ℕ) (hX : (X + 1) % 3^(i+1) = 0) :
    ∃ r < 3, (4^(3^i*r)*X + 1) % 3^(i+2) = 0 := by
  obtain ⟨w, hw, w3⟩ := four_pow_three_pow i
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hX
  refine ⟨t % 3, Nat.mod_lt _ (by norm_num), ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  have ww : w = 3*(w/3) + 1 := by omega
  generalize w/3 = v at ww
  subst ww
  have tt := (Nat.div_add_mod t 3).symm
  generalize t/3 = u at tt
  have X' : (X : ℤ) = 3^(i+1)*t - 1 := by
    have : (X : ℤ) + 1 = 3^(i+1)*t := by exact_mod_cast ht
    linarith
  have e : (4^(3^i*(t%3)) : ℤ) = (1 + 3^(i+1)*(3*v+1))^(t%3) := by
    rw [pow_mul]; exact_mod_cast congrArg (· ^ (t%3)) hw
  rw [← Int.natCast_dvd_natCast]; push_cast
  rw [e, X']
  have tc : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases tc with h|h|h <;> rw [h] at tt ⊢ <;> rw [tt] <;> push_cast
  · exact ⟨u, by ring⟩
  · exact ⟨u - v + 3^i*(3*u+1)*(3*v+1), by ring⟩
  · exact ⟨u - 2*v - 3^i*(3*v+1)^2 + 3^i*(3*u+2)*(2*(3*v+1) + 3^(i+1)*(3*v+1)^2), by ring⟩

/-- Iterated lift from mod 3 to mod 3^(i+2). -/
theorem lift_all (i y : ℕ) (hy : (y + 1) % 3 = 0) :
    ∃ e < 3^(i+1), (4^e*y + 1) % 3^(i+2) = 0 := by
  induction i with
  | zero =>
    obtain ⟨r, hr, h⟩ := lift 0 y (by simpa using hy)
    exact ⟨r, by simpa using hr, by simpa using h⟩
  | succ i ih =>
    obtain ⟨e, he, h⟩ := ih
    obtain ⟨r, hr, h'⟩ := lift (i+1) (4^e*y) h
    refine ⟨3^(i+1)*r + e, ?_, ?_⟩
    · have : 3^(i+1)*r ≤ 3^(i+1)*2 := Nat.mul_le_mul_left _ (by omega)
      rw [pow_succ 3 (i+1)]; omega
    · rw [pow_add, Nat.mul_assoc]; exact h'

theorem shift (i e y s : ℕ) (h : (4^e*y + 1) % 3^(i+2) = 0) :
    (4^(e + 3^(i+1)*s)*y + 1) % 3^(i+2) = 0 := by
  obtain ⟨w, hw, -⟩ := four_pow_three_pow (i+1)
  have m1 : 4^(3^(i+1)*s) ≡ 1 [MOD 3^(i+2)] := by
    rw [pow_mul, hw]
    have : 1 + 3^(i+2)*w ≡ 1 [MOD 3^(i+2)] := by
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    simpa using this.pow s
  have : 4^(e + 3^(i+1)*s)*y + 1 ≡ 4^e*y + 1 [MOD 3^(i+2)] := by
    rw [show 4^(e + 3^(i+1)*s)*y = 4^e*y*4^(3^(i+1)*s) by rw [pow_add]; ring]
    simpa using (m1.mul_left (4^e*y)).add_right 1
  rw [this]; exact h

/-! ### The subgroup K = ⟨g⟩ of (ℤ/q)ˣ as a finset -/

open Pointwise

variable {q : ℕ} [hq : Fact q.Prime]

/-- K = {g^s : s < ord_q(g)}. -/
noncomputable def Sub (g : ZMod q) : Finset (ZMod q) :=
  (Finset.range (orderOf g)).image (fun s => g^s)

theorem order_pos {g : ZMod q} (hg : g ≠ 0) : 0 < orderOf g :=
  orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1, by have := hq.out.two_le; omega, ZMod.pow_card_sub_one_eq_one hg⟩)

section
variable {g : ZMod q}

theorem pow_mem (hg : g ≠ 0) (k : ℕ) : g^k ∈ Sub g := by
  unfold Sub
  rw [Finset.mem_image]
  exact ⟨k % orderOf g, Finset.mem_range.mpr (Nat.mod_lt _ (order_pos hg)), pow_mod_orderOf _ _⟩

theorem card_Sub : (Sub g).card = orderOf g := by
  unfold Sub
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  exact pow_injOn_Iio_orderOf (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) e

theorem mem_Sub {x : ZMod q} (hx : x ∈ Sub g) : ∃ s < orderOf g, g^s = x := by
  unfold Sub at hx
  obtain ⟨s, hs, e⟩ := Finset.mem_image.mp hx
  exact ⟨s, Finset.mem_range.mp hs, e⟩

theorem mul_mem_Sub (hg : g ≠ 0) {x y : ZMod q} (hx : x ∈ Sub g) (hy : y ∈ Sub g) :
    x*y ∈ Sub g := by
  obtain ⟨a, -, rfl⟩ := mem_Sub hx
  obtain ⟨b, -, rfl⟩ := mem_Sub hy
  rw [← pow_add]; exact pow_mem hg _

theorem inv_Sub (hg : g ≠ 0) {x : ZMod q} (hx : x ∈ Sub g) : ∃ y ∈ Sub g, y*x = 1 := by
  obtain ⟨a, ha, rfl⟩ := mem_Sub hx
  refine ⟨g^(orderOf g - a), pow_mem hg _, ?_⟩
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ha), pow_orderOf_eq_one]

/-- If γ ∈ ⟨g⟩, the products γ^r·g^s with s < ord g cover ⟨g⟩. -/
theorem coset (hg : g ≠ 0) {γ : ZMod q} (hγ : ∃ a, g^a = γ) (r : ℕ)
    {x : ZMod q} (hx : x ∈ Sub g) :
    ∃ s < orderOf g, γ^r * g^s = x := by
  obtain ⟨a, ha⟩ := hγ
  obtain ⟨b, hb, rfl⟩ := mem_Sub hx
  set n := orderOf g
  have npos : 0 < n := order_pos hg
  set c := a*r
  refine ⟨(b + n*c - c) % n, Nat.mod_lt _ npos, ?_⟩
  have hc : c ≤ n*c := Nat.le_mul_of_pos_left c npos
  rw [← ha, ← pow_mul, ← pow_add, ← pow_mod_orderOf, Nat.add_mod_mod,
    show c + (b + n*c - c) = b + n*c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

end

/-! ### Steered levels -/

/-- The subgroup generator g = 4^(3^(i+1)). -/
abbrev gen (q i : ℕ) : ZMod q := (4 : ZMod q)^(3^(i+1))

/-- The cost of one steered step at level i. -/
noncomputable abbrev cost (q i : ℕ) : ℕ := 2*3^(i+1)*orderOf (gen q i) - 1

/-- Every residue d ∈ D, shifted by β, holds an i-ready ancestor of m
within k steered steps. -/
def Good (q i m k : ℕ) (D : Finset (ZMod q)) (β : ZMod q) : Prop :=
  ∀ d ∈ D, ∃ z t : ℕ, (z : ZMod q) = d + β ∧ (z + 1) % 3^(i+1) = 0 ∧
    t ≤ k*cost q i ∧ run z t = m

theorem level (i : ℕ) (h2 : (2 : ZMod q) ≠ 0) (h3 : (3 : ZMod q) ≠ 0)
    (hg : gen q i ≠ 0) (hγ : ∃ a, (gen q i)^a = (4 : ZMod q)^(3^i))
    (m : ℕ) (hm : (m + 1) % 3^(i+1) = 0) (hmq : (m : ZMod q) ≠ 0) (k : ℕ) :
    ∃ D β, β ≠ 0 ∧ (∀ h ∈ Sub (gen q i), ∀ d ∈ D, h*d ∈ D) ∧
      min q (k*((Sub (gen q i)).card - 1) + 1) ≤ D.card ∧ Good q i m k D β := by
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
    have npos : 0 < orderOf (gen q i) := order_pos hg
    let B := (Sub (gen q i)).image (β * ·)
    let D' := (D + B).image (fun x => 2*3⁻¹*x)
    have c23 : (2 : ZMod q)*3⁻¹ ≠ 0 := mul_ne_zero h2 (inv_ne_zero h3)
    refine ⟨D', -3⁻¹, neg_ne_zero.mpr (inv_ne_zero h3), ?_, ?_, ?_⟩
    · -- invariance
      intro h hh x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d, hd, b, hb, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨h*d + β*(h*h₁), Finset.mem_add.mpr
        ⟨h*d, inv h hh d hd, β*(h*h₁), Finset.mem_image.mpr ⟨h*h₁, mul_mem_Sub hg hh hh₁, rfl⟩,
          rfl⟩, ?_⟩
      ring
    · -- Cauchy–Davenport
      have cB : B.card = (Sub (gen q i)).card :=
        Finset.card_image_of_injective _ (mul_right_injective₀ hβ)
      have cD' : D'.card = (D + B).card :=
        Finset.card_image_of_injective _ (mul_right_injective₀ c23)
      have Hne : (Sub (gen q i)).Nonempty := ⟨1, by simpa using pow_mem hg 0⟩
      have Dne : D.Nonempty := by
        rw [← Finset.card_pos]
        have := hq.out.two_le
        omega
      have cd : min q (D.card + B.card - 1) ≤ (D + B).card :=
        ZMod.cauchy_davenport hq.out Dne (Hne.image _)
      rw [cB] at cd
      rw [cD']
      have hH : 1 ≤ (Sub (gen q i)).card := Finset.card_pos.mpr Hne
      have e : (k+1)*((Sub (gen q i)).card - 1) =
          k*((Sub (gen q i)).card - 1) + ((Sub (gen q i)).card - 1) := by ring
      rw [e]
      omega
    · -- the steered step
      unfold Good; intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨d, hd, b, hb, rfl⟩ := Finset.mem_add.mp hw
      obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨h', hh', e'⟩ := inv_Sub hg hh₁
      obtain ⟨y, t, ey, ry, ty, run_y⟩ := good (h'*d) (inv h' hh' d hd)
      obtain ⟨r, hr, mr⟩ := lift i y ry
      obtain ⟨s, hs, es⟩ := coset hg hγ r hh₁
      have me := shift i (3^i*r) y s mr
      obtain ⟨eq3, rz, run_z⟩ := back_step i y (3^i*r + 3^(i+1)*s) me
      refine ⟨(2*4^(3^i*r + 3^(i+1)*s)*y - 1)/3, 2*(3^i*r + 3^(i+1)*s)+1 + t, ?_, rz, ?_, ?_⟩
      · generalize hZ : (2*4^(3^i*r + 3^(i+1)*s)*y - 1)/3 = Z at eq3
        have c := congrArg (fun r : ℕ => (r : ZMod q)) eq3
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at c
        have p4 : (4 : ZMod q)^(3^i*r + 3^(i+1)*s) = h₁ := by
          rw [pow_add, pow_mul, pow_mul, ← es]
        rw [ey, p4] at c
        have : (Z : ZMod q) = 3⁻¹ * (2*(h₁*(h'*d + β)) - 1) := by
          rw [← mul_assoc 2, ← c]; field_simp; ring
        rw [this]
        have hd' : h₁*(h'*d) = d := by rw [← mul_assoc, mul_comm h₁ h', e', one_mul]
        rw [mul_add, hd']
        field_simp; ring
      · have ty' := ty
        unfold cost at ty' ⊢
        set n := orderOf (gen q i)
        set P := 3^i
        have p1 : 3^(i+1) = 3*P := by rw [pow_succ]; ring
        rw [p1] at ty' ⊢
        have a1 : P*r ≤ P*2 := Nat.mul_le_mul_left _ (by omega)
        have a2 : P*s ≤ P*(n-1) := Nat.mul_le_mul_left _ (by omega)
        have a3 : P*(n-1) + P = P*n := by
          rw [← Nat.mul_succ]; congr 1; omega
        have a4 : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
        have e1 : 3*P*s = 3*(P*s) := by ring
        have e2 : 2*(3*P)*n = 6*(P*n) := by ring
        have e3 : (k+1)*(6*(P*n)-1) = k*(6*(P*n)-1) + (6*(P*n)-1) := by ring
        rw [e2] at ty'
        rw [e1, e2, e3]
        have : 1 ≤ P*n := Nat.mul_pos (by omega) npos
        omega
      · rw [run_add, run_z, run_y]

/-- If ⌈(q−1)/(n−1)⌉ ≤ K, every residue class mod q holds an i-ready
ancestor of m within K·cost steps, where n = ord_q(4^(3^(i+1))). -/
theorem every_class (i : ℕ) (h2 : (2 : ZMod q) ≠ 0) (h3 : (3 : ZMod q) ≠ 0)
    (hg : gen q i ≠ 0) (hγ : ∃ a, (gen q i)^a = (4 : ZMod q)^(3^i))
    (m : ℕ) (hm : (m + 1) % 3^(i+1) = 0) (hmq : (m : ZMod q) ≠ 0)
    (K : ℕ) (hK : q ≤ K*(orderOf (gen q i) - 1) + 1) (c : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q) = c ∧ (z + 1) % 3^(i+1) = 0 ∧
      t ≤ K*cost q i ∧ run z t = m := by
  obtain ⟨D, β, -, -, card, good⟩ := level i h2 h3 hg hγ m hm hmq K
  rw [card_Sub] at card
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

theorem small_ne_zero (h5 : 5 ≤ q) (e : ℕ) :
    (2 : ZMod q) ≠ 0 ∧ (3 : ZMod q) ≠ 0 ∧ (4 : ZMod q)^e ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using cast_ne_zero h5 1 0
  · simpa using cast_ne_zero h5 0 1
  · have := cast_ne_zero (q := q) h5 (2*e) 0
    have e4 : ((2^(2*e)*3^0 : ℕ) : ZMod q) = (4 : ZMod q)^e := by
      push_cast; rw [pow_mul]; norm_num
    rwa [e4] at this

/-- The explicit time bound: ⌈(q−1)/(n−1)⌉·cost + 4·3^(i+1) for the target,
plus 2·ord_q(4)·x to lift the ancestor above x. -/
noncomputable def bound (q i x : ℕ) : ℕ :=
  2*orderOf (4 : ZMod q)*x + ((q-2)/(orderOf (gen q i) - 1) + 1)*cost q i + 4*3^(i+1)

/-- Explicit `Progressions.uniform_time` for a prime modulus q ≥ 5 at the
3-adic level i, provided 4^(3^i) ∈ ⟨4^(3^(i+1))⟩ mod q and 4^(3^i) ≠ 1. -/
theorem uniform_time_level (h5 : 5 ≤ q) (i : ℕ)
    (hγ : ∃ a, (gen q i)^a = (4 : ZMod q)^(3^i)) (h1 : (4 : ZMod q)^(3^i) ≠ 1)
    (x m : ℕ) (hm : m % 3 ≠ 0) :
    ∃ j t, t ≤ bound q i x ∧ run (x + q*j) t = m := by
  obtain ⟨h2, h3, hg⟩ := small_ne_zero (q := q) h5 (3^(i+1))
  obtain ⟨-, -, h4'⟩ := small_ne_zero (q := q) h5 1
  rw [pow_one] at h4'
  -- a ready predecessor m₁ of m
  obtain ⟨m₁, t₁, r₁, ht₁, run₁⟩ : ∃ m₁ t₁ : ℕ, (m₁ + 1) % 3 = 0 ∧ t₁ ≤ 1 ∧ run m₁ t₁ = m := by
    by_cases h : m % 3 = 2
    · exact ⟨m, 0, by omega, by omega, rfl⟩
    · refine ⟨2*m, 1, by omega, le_refl _, ?_⟩
      simp only [run, step]; split <;> omega
  -- an i-ready predecessor m₂ prime to q
  obtain ⟨m₂, t₂, r₂, q₂, ht₂, run₂⟩ : ∃ m₂ t₂ : ℕ, (m₂ + 1) % 3^(i+1) = 0 ∧
      (m₂ : ZMod q) ≠ 0 ∧ t₂ ≤ 4*3^(i+1) - 1 ∧ run m₂ t₂ = m₁ := by
    obtain ⟨e, he, me⟩ := lift_all i m₁ r₁
    obtain ⟨-, rz, run_z⟩ := back_step i m₁ e me
    have P1 : 1 ≤ 3^i := Nat.one_le_pow _ _ (by norm_num)
    have p1 : 3^(i+1) = 3*3^i := by rw [pow_succ]; ring
    by_cases h : (((2*4^e*m₁ - 1)/3 : ℕ) : ZMod q) = 0
    · obtain ⟨r, hr, mr⟩ := lift i _ rz
      obtain ⟨eq3, rz', run_z'⟩ := back_step i _ _ mr
      refine ⟨_, _, rz', ?_, ?_, by rw [run_add, run_z', run_z]⟩
      · intro hz
        have c := congrArg (fun r : ℕ => (r : ZMod q)) eq3
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
          hz, h] at c
        simp at c
      · have : 3^i*r ≤ 3^i*2 := Nat.mul_le_mul_left _ (by omega)
        omega
    · exact ⟨_, _, rz, h, by omega, run_z⟩
  -- an ancestor in the class of x
  have n2 : 2 ≤ orderOf (gen q i) := by
    have := order_pos hg
    by_contra h
    have h1' : orderOf (gen q i) = 1 :=
      le_antisymm (Nat.lt_succ_iff.mp (not_le.mp h)) this
    rw [orderOf_eq_one_iff] at h1'
    obtain ⟨a, ha⟩ := hγ
    rw [h1', one_pow] at ha
    exact h1 ha.symm
  set n := orderOf (gen q i)
  have hK : q ≤ ((q-2)/(n-1) + 1)*(n-1) + 1 := by
    have := Nat.div_add_mod (q-2) (n-1)
    have := Nat.mod_lt (q-2) (show 0 < n-1 by omega)
    have e : ((q-2)/(n-1) + 1)*(n-1) = (n-1)*((q-2)/(n-1)) + (n-1) := by ring
    rw [e]; omega
  obtain ⟨z, t, ez, rz, ht, runz⟩ := every_class i h2 h3 hg hγ m₂ r₂ q₂ _ hK (x : ZMod q)
  -- lift it above x without changing the class
  set o := orderOf (4 : ZMod q)
  have opos : 0 < o := order_pos h4'
  set z' := 4^(o*x)*z
  have ez' : (z' : ZMod q) = x := by
    simp only [z', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_mul, pow_orderOf_eq_one, one_pow, one_mul, ez]
  have big : x ≤ z' := by
    have a : x < 4^x := Nat.lt_pow_self (by norm_num)
    have b : 4^x ≤ 4^(o*x) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left x opos)
    have c : 1 ≤ z := by
      rcases Nat.eq_zero_or_pos z with h|h
      · rw [h, zero_add] at rz
        have := Nat.one_lt_pow (n := i+1) (by omega) (by norm_num : 1 < 3)
        rw [Nat.mod_eq_of_lt this] at rz; omega
      · exact h
    calc x ≤ 4^(o*x) := by omega
      _ = 4^(o*x)*1 := (mul_one _).symm
      _ ≤ z' := Nat.mul_le_mul_left _ c
  have dvd : q ∣ z' - x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    ((ZMod.natCast_eq_natCast_iff' z' x q).mp ez'))
  refine ⟨(z' - x)/q, 2*(o*x) + t + t₂ + t₁, ?_, ?_⟩
  · show 2*(o*x) + t + t₂ + t₁ ≤ 2*o*x + ((q-2)/(n-1) + 1)*cost q i + 4*3^(i+1)
    have e : 2*o*x = 2*(o*x) := by ring
    have : 1 ≤ 3^(i+1) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · rw [Nat.mul_div_cancel' dvd, Nat.add_sub_cancel' big, run_add, run_add, run_add,
      run_four_pow, runz, run₂, run₁]

/-- The same statement in the shape of `Progressions.uniform_time`. -/
theorem uniform_time_explicit (h5 : 5 ≤ q) (i : ℕ)
    (hγ : ∃ a, (gen q i)^a = (4 : ZMod q)^(3^i)) (h1 : (4 : ZMod q)^(3^i) ≠ 1) (x : ℕ) :
    ∃ T, T = bound q i x ∧ ∀ m : ℕ, m % 3 ≠ 0 → ∃ j t, t ≤ T ∧ run (x + q*j) t = m :=
  ⟨_, rfl, uniform_time_level h5 i hγ h1 x⟩

/-- Level i = 0: every prime q ≥ 5 with 4 ∈ ⟨64⟩ mod q (equivalently
3 ∤ ord_q(4)). -/
theorem uniform_time_prime (h5 : 5 ≤ q) (h4 : ∃ a, (64 : ZMod q)^a = 4)
    (x m : ℕ) (hm : m % 3 ≠ 0) :
    ∃ j t, t ≤ bound q 0 x ∧ run (x + q*j) t = m := by
  refine uniform_time_level h5 0 (by norm_num [gen]; exact h4) ?_ x m hm
  intro h
  obtain ⟨-, h3, -⟩ := small_ne_zero (q := q) h5 0
  apply h3
  norm_num at h
  linear_combination h

/-- Non-vacuity at level 0: q = 5 (64 ≡ 4 mod 5). -/
theorem five : ∀ x m : ℕ, m % 3 ≠ 0 → ∃ j t, t ≤ bound 5 0 x ∧ run (x + 5*j) t = m :=
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  uniform_time_prime (le_refl 5) ⟨1, by rfl⟩

/-- Non-vacuity at level 1: q = 13, where ord_13(4) = 6 and 3 ∣ 6, so level 0
does not apply. Here 4^9 ≡ 4^3 ≡ −1 (mod 13). -/
theorem gen13 : (gen 13 1)^1 = (4 : ZMod 13)^(3^1) := by decide
theorem four13 : (4 : ZMod 13)^(3^1) ≠ 1 := by decide

theorem thirteen : ∀ x m : ℕ, m % 3 ≠ 0 → ∃ j t, t ≤ bound 13 1 x ∧ run (x + 13*j) t = m :=
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  uniform_time_level (by norm_num) 1 ⟨1, gen13⟩ four13

end Collatz.Steer
