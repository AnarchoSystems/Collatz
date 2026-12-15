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

/-! Comparing nominal gains of paths steered to common endpoints. -/

namespace Collatz.Gain

open Finset

private theorem sumTotal (f : ℕ → ℕ) (a m : ℕ) :
    ∑ i ∈ range m, f (a+i) = total f a m := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [sum_range_succ, ih, total]

private noncomputable def q : ℝ := 199 / 200

private theorem qp : 0 < q := by norm_num [q]

private theorem shell (x k : ℕ) (S : Finset ℕ)
    (inj : Function.Injective (run x))
    (floor8 : ∀ i, 8 ≤ run x i)
    (band : ∀ i ∈ S, 2^k ≤ run x i ∧ run x i < 2^(k+1)) :
    (S.card : ℝ) ≤ 3 * 2^k * q^k := by
  have pq := qp
  let L := S.filter fun i => (run x (i+k) : ℝ) ≤ (2:ℝ)^k * q^(2*k)
  have low : (L.card : ℝ) ≤ 2^k * q^(2*k) := by
    have hc : L.card ≤ (Icc 1 ⌊(2:ℝ)^k * q^(2*k)⌋₊).card := by
      apply card_le_card_of_injOn (fun i => run x (i+k))
      · intro i hi
        have h := (mem_filter.mp hi).2
        exact mem_Icc.mpr ⟨Nat.le_trans (by decide : 1 ≤ 8) (floor8 _), Nat.le_floor h⟩
      · intro i _ j _ e
        exact Nat.add_right_cancel (inj e)
    rw [Nat.card_Icc] at hc
    exact le_trans (Nat.cast_le.mpr (by omega)) (Nat.floor_le (by positivity))
  let H := S \ L
  have heavy (i : ℕ) (hi : i ∈ H) :
      28^k * q^k ≤ 2 * (weight (run x i) k : ℝ) := by
    obtain ⟨hS, hn⟩ := mem_sdiff.mp hi
    have ha : (2:ℝ)^k * q^(2*k) < run x (i+k) :=
      lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hS,h⟩))
    have hb : (run x i : ℝ) < 2^(k+1) := by exact_mod_cast (band i hS).2
    have hc : ((28:ℝ)^k)^2 * run x (i+k) ≤ (weight (run x i) k : ℝ)^2 * run x i := by
      rw [run_add]
      exact_mod_cast weight_bound (run x i) k (fun j _ => by rw [← run_add]; exact floor8 _)
    have hd := (mul_le_mul_of_nonneg_left ha.le (sq_nonneg ((28:ℝ)^k))).trans
      (hc.trans (mul_le_mul_of_nonneg_left hb.le (sq_nonneg _)))
    rw [mul_comm 2 k, pow_mul, pow_succ (2:ℝ) k] at hd
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^k by positivity)
    nlinarith [mul_nonneg (sq_nonneg (weight (run x i) k : ℝ))
      (show (0:ℝ) ≤ 2^k by positivity)]
  have budget : (∑ i ∈ H, weight (run x i) k) ≤ 55^k := by
    rw [← sum_image (f := fun z => weight z k) inj.injOn]
    have sub : H.image (run x) ⊆ Ico (2^k) (2^k + 2^k) := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨a,b⟩ := band i (mem_sdiff.mp hi).1
      rw [pow_succ] at b
      exact mem_Ico.mpr ⟨a,by omega⟩
    refine le_trans (sum_le_sum_of_subset sub) ?_
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sumTotal (fun z => weight z k), mass]
  have high : (H.card : ℝ) ≤ 2 * 2^k * q^k := by
    have hh := sum_le_sum heavy
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at hh
    have hB : (∑ i ∈ H, (weight (run x i) k : ℝ)) ≤ 55^k := by exact_mod_cast budget
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 28^k * q^k by positivity)
    refine hh.trans ((mul_le_mul_of_nonneg_left hB (by norm_num)).trans ?_)
    have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 55)
      (show (55:ℝ) ≤ 2*q*28*q by norm_num [q]) k
    simp only [mul_pow] at hq
    linarith
  have hs : S.card = H.card + L.card :=
    (card_sdiff_add_card_eq_card (filter_subset _ _)).symm
  have less := pow_le_pow_of_le_one pq.le (show q ≤ 1 by norm_num [q]) (show k ≤ 2*k by omega)
  rw [hs, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left less (by positivity : (0:ℝ) ≤ 2^k)]

theorem reciprocal {x : ℕ} (inj : Function.Injective (run x))
    (floor8 : ∀ i, 8 ≤ run x i) (N : ℕ) :
    ∑ i ∈ range N, (1:ℝ) / run x i ≤ 600 := by
  let f := fun i => Nat.log 2 (run x i)
  let M := (range N).sup f + 1
  have hh : ∀ i ∈ range N, f i ∈ range M :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hh]
  have pq := qp
  calc
    _ ≤ ∑ j ∈ range M, 3 * q^j := by
      apply sum_le_sum
      intro j _
      let S := (range N).filter (fun i => f i = j)
      have band (i : ℕ) (hi : i ∈ S) : 2^j ≤ run x i ∧ run x i < 2^(j+1) := by
        rw [← (mem_filter.mp hi).2]
        exact ⟨Nat.pow_log_le_self _ (by have := floor8 i; omega),
          Nat.lt_pow_succ_log_self (by decide) _⟩
      calc
        _ ≤ ∑ _i ∈ S, (1:ℝ) / 2^j := by
          apply sum_le_sum
          intro i hi
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (band i hi).1)
        _ ≤ 3*q^j := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
          apply (div_le_iff₀ (by positivity)).mpr
          linarith [shell x j S inj floor8 band]
    _ ≤ 600 := by
      rw [← mul_sum,geom_sum_eq (show q ≠ 1 by norm_num [q])]
      unfold q
      have hn : (0:ℝ) ≤ (199/200:ℝ)^M := by positivity
      generalize ((199/200:ℝ)^M) = w at hn ⊢
      norm_num
      linarith

noncomputable def gain (x t : ℕ) : ℝ := 3^(odds x t) / 2^t

theorem gain_pos (x t : ℕ) : 0 < gain x t := by unfold gain; positivity

theorem gain_add (x t s : ℕ) : gain x (t+s) = gain x t * gain (run x t) s := by
  unfold gain
  rw [odds_add, pow_add, pow_add]
  ring

theorem stretch (x t : ℕ) : gain x t * x ≤ run x t := by
  obtain ⟨c,h,_⟩ := cycle_eq x t
  unfold gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (run x t : ℝ)]
  exact_mod_cast (show 3^odds x t * x ≤ 2^t * run x t by omega)

private theorem local_bound (x : ℕ) (hx : 0 < x) :
    (run x 1 : ℝ) ≤ gain x 1 * x * Real.exp (1 / (x : ℝ)) := by
  have h : (0:ℝ) < x := by exact_mod_cast hx
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (x : ℝ)))
    (mul_pos (gain_pos x 1) h).le
  apply le_trans _ h1
  have h2 : (2:ℝ) * step x ≤ 3^(x%2) * (x+1:ℝ) := by
    exact_mod_cast (show 2 * step x ≤ 3^(x%2) * (x+1) by
      unfold step
      split
      · rename_i e; rw [e,pow_zero]; omega
      · rw [show x%2=1 by omega,pow_one]; omega)
  simp only [run,odds,gain,add_zero,pow_one]
  field_simp
  nlinarith

theorem bounded {x : ℕ} (inj : Function.Injective (run x))
    (floor8 : ∀ i, 8 ≤ run x i) (N : ℕ) :
    (run x N : ℝ) ≤ gain x N * (x * Real.exp 600) := by
  suffices (run x N : ℝ) ≤ gain x N * x *
      Real.exp (∑ i ∈ range N, (1:ℝ) / run x i) by
    rw [← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (reciprocal inj floor8 N)) (mul_nonneg (gain_pos _ _).le (by positivity)))
  induction N with
  | zero => simp [gain,run,odds]
  | succ N ih =>
    rw [gain_add, run_add, sum_range_succ,Real.exp_add]
    refine (local_bound _ (Nat.lt_of_lt_of_le (by decide : 0 < 8) (floor8 N))).trans ?_
    have h := mul_le_mul_of_nonneg_left ih (gain_pos (run x N) 1).le
    exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans (le_of_eq (by ring))

theorem high {x : ℕ} (h : Function.Injective (run x)) (i : ℕ) : 8 ≤ run x i := by
  by_contra! hsmall
  have ne : run x i ≠ 0 := by
    intro e
    have e' : run x (i+1) = run x i := by rw [run_add,e]; rfl
    have := h e'
    omega
  obtain ⟨t,ht⟩ := hits _ (small _ (by omega) hsmall)
  have e : run x (i+t+2) = run x (i+t) := by
    rw [run_add x (i+t),run_add x i,ht]
    rfl
  have := h e
  omega

theorem suffix {x : ℕ} (h : Function.Injective (run x)) (i : ℕ) :
    Function.Injective (run (run x i)) := by
  intro j k e
  rw [← run_add, ← run_add] at e
  exact Nat.add_left_cancel (h e)

theorem injective_of_suffix {x i : ℕ} (h : Function.Injective (run (run x i))) :
    Function.Injective (run x) := by
  intro j k e
  apply h
  rw [← run_add, ← run_add, add_comm i j, add_comm i k, run_add, run_add, e]

noncomputable def height (x : ℕ) := ⨆ t, (run x t : ℝ) / gain x t

theorem ratio_le_height {x : ℕ} (h : Function.Injective (run x)) (t : ℕ) :
    (run x t : ℝ) / gain x t ≤ height x := by
  apply le_ciSup _ t
  refine ⟨x * Real.exp 600, ?_⟩
  rintro _ ⟨i,rfl⟩
  rw [div_le_iff₀ (gain_pos _ _),mul_comm]
  exact bounded h (high h) i

theorem lower {x : ℕ} (h : Function.Injective (run x)) : (x : ℝ) ≤ height x := by
  simpa [gain,run,odds] using ratio_le_height h 0

theorem linear {x : ℕ} (h : Function.Injective (run x)) (t : ℕ) :
    height (run x t) = gain x t * height x := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    have a := ratio_le_height h (t+i)
    rw [run_add,gain_add,div_le_iff₀ (mul_pos (gain_pos _ _) (gain_pos _ _))] at a
    rw [div_le_iff₀ (gain_pos _ _)]
    exact a.trans (le_of_eq (by ring))
  · rw [mul_comm,← le_div_iff₀ (gain_pos _ _)]
    apply ciSup_le
    intro i
    have a := ratio_le_height (suffix h t) i
    rw [div_le_iff₀ (gain_pos _ _),← run_add,add_comm t i,run_add] at a
    have b := (stretch (run x i) t).trans a
    rw [div_le_iff₀ (gain_pos _ _)]
    apply le_of_mul_le_mul_left _ (gain_pos (run x i) t)
    refine b.trans (le_of_eq ?_)
    have e := gain_add x (t) i
    rw [add_comm t i,gain_add] at e
    have hne := (gain_pos x t).ne'
    field_simp
    linear_combination -(height (run x t)) * e

def Locked (x : ℕ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t y s, run y s = run x t →
    gain y s = gain x t ∨ gain y s ≤ q * gain x t

private theorem next_height {x : ℕ} (hx : Function.Injective (run x)) :
    ∃ z, Function.Injective (run z) ∧ height x < height z ∧
      ∀ w, Function.Injective (run w) → height x < height w → height z ≤ height w := by
  classical
  have h2 : Function.Injective (run (2*x)) := by
    apply injective_of_suffix (i := 1)
    have h : run (2*x) 1 = x := by simp [run,step]
    rw [h]; exact hx
  have gt : height x < height (2*x) := by
    have e := linear h2 1
    have h : run (2*x) 1 = x := by simp [run,step]
    rw [h] at e
    norm_num [gain,odds] at e
    have px := high hx 0
    simp [run] at px
    have : (0:ℝ) < x := by positivity
    linarith [lower hx]
  obtain ⟨M,hM⟩ := exists_nat_gt (height (2*x))
  let S := (range M).filter fun z => Function.Injective (run z) ∧ height x < height z
  have mem : 2*x ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (by exact_mod_cast lt_of_le_of_lt (lower h2) hM), h2, gt⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image S height ⟨_,mem⟩
  obtain ⟨_,i,l⟩ := mem_filter.mp hz
  refine ⟨z,i,l,fun w iw hw => ?_⟩
  by_cases e : w < M
  · exact hmin _ (mem_filter.mpr ⟨mem_range.mpr e,iw,hw⟩)
  · exact (hmin _ mem).trans (hM.le.trans ((Nat.cast_le.mpr (le_of_not_gt e)).trans (lower iw)))

def Meets (x y : ℕ) := ∃ i j, run x i = run y j

theorem Meets.trans {x y z : ℕ} (a : Meets x y) (b : Meets y z) : Meets x z := by
  obtain ⟨i,j,e⟩ := a
  obtain ⟨s,t,f⟩ := b
  refine ⟨i+s,t+j,?_⟩
  rw [run_add,run_add z,e,← f,← run_add,← run_add,add_comm j s]

theorem component {n : ℕ} (hn : Function.Injective (run n)) :
    ∃ x, 0 < x ∧ Meets n x ∧ Locked x := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt (height n)
  let S := (range M).filter (Meets n)
  have mem : n ∈ S := mem_filter.mpr
    ⟨mem_range.mpr (by exact_mod_cast lt_of_le_of_lt (lower hn) hM),0,0,rfl⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image S height ⟨_,mem⟩
  have meet := (mem_filter.mp hx).2
  have inj : Function.Injective (run x) := by
    obtain ⟨i,j,e⟩ := meet
    apply injective_of_suffix (i := j)
    rw [← e]
    exact suffix hn i
  have px : 0 < x := by have a := high inj 0; simp [run] at a; omega
  have ph := lt_of_lt_of_le (Nat.cast_pos.mpr px) (lower inj)
  obtain ⟨z,_,gt,gap⟩ := next_height inj
  have pz := ph.trans gt
  refine ⟨x,px,meet,height x / height z,div_pos ph pz,(div_lt_one pz).mpr gt,?_⟩
  intro t y s e
  have iy : Function.Injective (run y) := by
    apply injective_of_suffix (i := s)
    rw [e]
    exact suffix inj t
  have l : height x ≤ height y := by
    by_cases h : y < M
    · exact hmin y (mem_filter.mpr ⟨mem_range.mpr h,meet.trans ⟨t,s,e.symm⟩⟩)
    · exact (hmin _ mem).trans (hM.le.trans ((Nat.cast_le.mpr (le_of_not_gt h)).trans (lower iy)))
  have a : gain y s * height y = gain x t * height x := by
    rw [← linear iy,← linear inj,e]
  rcases l.eq_or_lt with h | h
  · left
    rw [← h] at a
    exact mul_right_cancel₀ ph.ne' a
  · right
    rw [div_mul_eq_mul_div, le_div_iff₀ pz, mul_comm (height x), ← a]
    exact mul_le_mul_of_nonneg_left (gap y iy h) (gain_pos _ _).le

theorem no_repeat {x : ℕ} (px : 0 < x) (h : Locked x) :
    Function.Injective (run x) := by
  obtain ⟨q,hq,lq,b⟩ := h
  suffices ∀ i j, i < j → run x i ≠ run x j by
    intro i j e
    exact le_antisymm (le_of_not_gt (fun h => this j i h e.symm))
      (le_of_not_gt (fun h => this i j h e))
  intro i j lt e
  have hcyc : run (run x i) (j-i) = run x i := by
    rw [← run_add,Nat.add_sub_of_le lt.le,e]
  have g : gain (run x i) (j-i) < 1 := by
    unfold gain
    rw [div_lt_one (by positivity)]
    exact_mod_cast cycle_ratio _ _ (run_pos x i px) (by omega) hcyc
  have gj : gain x j < gain x i := by
    have := mul_lt_mul_of_pos_left g (gain_pos x i)
    rwa [mul_one,← gain_add,Nat.add_sub_of_le lt.le] at this
  have := mul_lt_mul_of_pos_right lq (gain_pos x j)
  rcases b j x i e with h | h <;> linarith

theorem criterion : NoDivergence ↔ ∀ x : ℕ, 0 < x → ¬ Locked x := by
  constructor
  · intro nd x px h
    obtain ⟨B,hB⟩ := nd x
    obtain ⟨i,j,l,_,e⟩ := pigeon B (run x) (fun i _ => hB i)
    exact l.ne (no_repeat px h e)
  intro no n
  by_cases inj : Function.Injective (run n)
  · obtain ⟨x,p,_,h⟩ := component inj
    exact (no x p h).elim
  unfold Function.Injective at inj
  push Not at inj
  obtain ⟨i,j,e,h⟩ := inj
  suffices ∀ a b, a < b → run n a = run n b → ∃ B, ∀ t, run n t ≤ B by
    rcases lt_or_gt_of_ne h with h | h
    · exact this i j h e
    · exact this j i h e.symm
  intro a b l eq
  refine ⟨pmax n b,?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t ≤ b
    · exact pmax_ge _ _ _ ht
    · have h := ih (a+(t-b)) (by omega)
      rwa [run_add,eq,← run_add,Nat.add_sub_of_le (by omega : b ≤ t)] at h

/-- A common endpoint with strictly larger gain from the alternative source.
There is no comparison of the sizes of x and y. -/
def Beaten (x : ℕ) : Prop :=
  ∃ t y s, run y s = run x t ∧ 3^odds x t * 2^s < 3^odds y s * 2^t

private theorem beats_iff (x t y s : ℕ) :
    3^odds x t * 2^s < 3^odds y s * 2^t ↔ gain x t < gain y s := by
  unfold gain
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem finite_test : NoDivergence ↔ ∀ x : ℕ, 0 < x → Beaten x := by
  constructor
  · intro nd x hx
    obtain ⟨B,hB⟩ := nd x
    obtain ⟨i,j,l,_,e⟩ := pigeon B (run x) (fun i _ => hB i)
    have hcyc : run (run x i) (j-i) = run x i := by
      rw [← run_add,Nat.add_sub_of_le l.le,e]
    refine ⟨j,x,i,e,(beats_iff x j x i).mpr ?_⟩
    have g : gain (run x i) (j-i) < 1 := by
      unfold gain
      rw [div_lt_one (by positivity)]
      exact_mod_cast cycle_ratio _ _ (run_pos x i hx) (by omega) hcyc
    have := mul_lt_mul_of_pos_left g (gain_pos x i)
    rwa [mul_one,← gain_add,Nat.add_sub_of_le l.le] at this
  intro h
  apply criterion.mpr
  intro x hx l
  obtain ⟨q,_,lt,b⟩ := l
  obtain ⟨t,y,s,e,g⟩ := h x hx
  have a := (beats_iff x t y s).mp g
  have := mul_lt_mul_of_pos_right lt (gain_pos x t)
  rcases b t y s e with c | c <;> linarith

end Collatz.Gain
