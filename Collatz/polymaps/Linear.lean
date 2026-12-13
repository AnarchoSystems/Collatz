import Collatz.polymaps.Decide

/-!
# A linear chain map with an exceptional preimage: `T x = x(x+7)/2`

Single-root chain maps `h(x) = (x+c)/2` (R11, `Collatz/polymaps/COMPUTABILITY.md`,
"Linear expanding factors"). A one-step preimage `d` of the periodic set
`S = {y : y + c = 2^e}` with `d + c = 2^v u` gives

    (2d + c)² + c(2^(v+2) − c) = 2^(E+v+2),

a generalized Ramanujan–Nagell equation with the trivial solution `u = 1`.
Bugeaud–Shorey (at most one solution unless `D ∈ {7, 23, 2^k − 1}`) leaves
only finitely many exceptional `v`. For `c = 7` the exceptions are
`D = 7` (Ramanujan–Nagell: `181² + 7 = 2^15` gives `d = 87`) and `D = 63`
(no admissible solution). Result: under the three named inputs, the orbit
of `x > 0` is eventually periodic iff `oddPart x + 7` is a power of two or
`oddPart x = 87` (`lin7_classification`).

Uniformly in odd `c ≥ 3` (`lin_uniform`): `decidePre (hlin c) M` decides
periodicity once the preimage solutions at the finitely many special `w`
(`special_bound`: `2^(w+3) ≤ c² + 23`) are bounded by `M`.
-/

namespace Collatz.Polymaps

/-- Bugeaud–Shorey 2001 (Le–Soydan survey, arXiv 2001.09617, Thm 2.1, case
`D₁ = 1`): for odd `D` other than `7`, `23` and `2^k − 1`, the equation
`x² + D = 2^n` has at most one solution. Stated with the exclusion of every
`D` with `D + 1` a power of two, which only weakens it. -/
def BugeaudShoreyUnique : Prop :=
  ∀ D x y n m : Nat, D % 2 = 1 → D ≠ 7 → D ≠ 23 → (∀ k, D + 1 ≠ 2^k) →
    x^2 + D = 2^n → y^2 + D = 2^m → x = y

/-- Expanding factor `(x+7)/2`. -/
def h7 (x : Nat) : Nat := (x + 7) / 2

theorem h7_pos : Pos h7 := fun x _ => by unfold h7; omega

theorem h7_S {y : Nat} (hy : y % 2 = 1) : oddPart (h7 y) = 1 ↔ ∃ e, y + 7 = 2^e := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := oddPart_eq_one (h7_pos y hy) h
    exact ⟨e + 1, by unfold h7 at he; rw [Nat.pow_succ]; omega⟩
  · rintro ⟨e, he⟩
    cases e with
    | zero => simp at he
    | succ e =>
      have : h7 y = 2^e := by unfold h7; rw [he, Nat.pow_succ]; omega
      rw [this, oddPart_two_pow]

theorem pow2_mod32 {k : Nat} (h : 2^k % 32 = 16) : k = 4 := by
  rcases Nat.lt_or_ge k 5 with l | g
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with r | r | r | r | r <;> subst r <;> simp_all
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [Nat.pow_add] at h; simp at h

/-- **Key step.** An odd `d` outside `S` whose chain successor lies in `S`
is `87`. -/
theorem h7_preimage (RN : RamanujanNagell) (BS : BugeaudShorey) (BSU : BugeaudShoreyUnique)
    {d : Nat} (hd : d % 2 = 1) (nS : oddPart (h7 d) ≠ 1)
    (hS : oddPart (h7 (cstep h7 d)) = 1) : d = 87 := by
  obtain ⟨w, hw, hu⟩ := decomp (h7 d) (h7_pos d hd)
  have hcs : cstep h7 d % 2 = 1 := mul_odd hd hu
  obtain ⟨E, hE⟩ := oddPart_eq_one (h7_pos _ hcs) hS
  have u_ne : oddPart (h7 d) ≠ 1 := nS
  have u3 : 3 ≤ oddPart (h7 d) := by omega
  -- d + 7 = P u and d u + 7 = 2^(E+1)
  have dP : d + 7 = 2^(w+1) * oddPart (h7 d) := by
    have : h7 d * 2 = d + 7 := by unfold h7; omega
    rw [Nat.pow_succ, Nat.mul_comm (2^w) 2, Nat.mul_assoc]; omega
  have du : d * oddPart (h7 d) + 7 = 2^(E+1) := by
    have hE' : (d * oddPart (h7 d) + 7) / 2 = 2^E := hE
    have hcs' : d * oddPart (h7 d) % 2 = 1 := hcs
    rw [Nat.pow_succ]; omega
  have key : (2*d+7)^2 + 28 * 2^(w+1) = 4 * 2^(w+1) * 2^(E+1) + 49 := by
    rw [← du]
    have : 4 * 2^(w+1) * (d * oddPart (h7 d) + 7) = 4 * d * (2^(w+1) * oddPart (h7 d)) + 28 * 2^(w+1) := by
      grind
    rw [this, ← dP]; grind
  rcases w with _ | _ | w
  · -- D = 7
    have : (2*d+7)^2 + 7 = 2^(E+4) := by
      have : 2^(E+4) = 8 * 2^(E+1) := by rw [show E + 4 = (E+1) + 3 by omega, Nat.pow_add]; omega
      simp at key; omega
    rcases RN _ _ this with h | h | h | h | h <;> omega
  · -- D = 63 = 2^6 − 1
    have : (2*d+7)^2 + 2^(2+4) = 2^(E+5) + 1 := by
      have : 2^(E+5) = 16 * 2^(E+1) := by rw [show E + 5 = (E+1) + 4 by omega, Nat.pow_add]; omega
      simp at key; omega
    rcases BS 2 _ _ this with h | h
    · omega
    · simp at h; omega
  · -- D = 28P − 49 with P = 2^(w+3) ≥ 8: uniqueness against the trivial solution
    have P8 : 8 ≤ 2^(w+1+1+1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ w + 1 + 1 + 1 by omega); simpa using this
    have X : (2*d+7)^2 + (28 * 2^(w+1+1+1) - 49) = 2^((w+1+1+1) + 2 + (E+1)) := by
      have e : 2^((w+1+1+1) + 2 + (E+1)) = 4 * 2^(w+1+1+1) * 2^(E+1) := by
        rw [Nat.pow_add, Nat.pow_add]; grind
      rw [e]; omega
    have X0 : (2 * 2^(w+1+1+1) - 7)^2 + (28 * 2^(w+1+1+1) - 49) = 2^(2 * (w+1+1+1) + 2) := by
      obtain ⟨P, hP⟩ : ∃ P, P = 2^(w+1+1+1) := ⟨_, rfl⟩
      rw [← hP]
      have e2 : 2^(2 * (w+1+1+1) + 2) = 4 * P * P := by
        rw [Nat.pow_add, Nat.mul_comm 2, Nat.pow_mul, ← hP]; grind
      rw [e2]
      obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 8 := ⟨P - 8, by omega⟩
      rw [show 2 * (Q + 8) - 7 = 2 * Q + 9 by omega, show 28 * (Q + 8) - 49 = 28 * Q + 175 by omega]
      grind
    have Dodd : (28 * 2^(w+1+1+1) - 49) % 2 = 1 := by omega
    have D1 : ∀ k, (28 * 2^(w+1+1+1) - 49) + 1 ≠ 2^k := by
      intro k hk
      have m : (28 * 2^(w+1+1+1) - 49 + 1) % 32 = 16 := by
        rw [show w + 1 + 1 + 1 = w + 3 by omega, Nat.pow_add] at *
        omega
      rw [hk] at m
      have := pow2_mod32 m
      subst this
      omega
    have eq := BSU _ _ _ _ _ Dodd (by omega) (by omega) D1 X X0
    -- 2d + 7 = 2P − 7 forces d + 7 = P, i.e. u = 1
    have : d + 7 = 2^(w+1+1+1) := by omega
    rw [this] at dP
    have : 2^(w+1+1+1) * 1 = 2^(w+1+1+1) * oddPart (h7 d) := by omega
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) this
    omega

theorem citer_dvd (h : Nat → Nat) (c i : Nat) : c ∣ citer h c i := by
  induction i with
  | zero => exact Nat.dvd_refl c
  | succ i ih => exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem divisors_87 {d : Nat} (hd : d ∣ 87) : d = 1 ∨ d = 3 ∨ d = 29 ∨ d = 87 :=
  (by decide : ∀ d < 88, 87 % d = 0 → d = 1 ∨ d = 3 ∨ d = 29 ∨ d = 87) d
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) (Nat.mod_eq_zero_of_dvd hd)

theorem oddPart_val {n : Nat} (k : Nat) {m : Nat} (hm : m % 2 = 1) (h : n = 2^k * m) : oddPart n = m := by
  subst h
  rw [Nat.mul_comm, oddPart_mul hm, oddPart_two_pow, Nat.mul_one]

/-- **Complete classification of `x(x+7)/2`** under `RamanujanNagell`,
`BugeaudShorey` and `BugeaudShoreyUnique`: the orbit of `x > 0` is
eventually periodic iff `oddPart x + 7` is a power of two or
`oddPart x = 87`; otherwise it tends to infinity (`dichotomy`). -/
theorem lin7_classification (RN : RamanujanNagell) (BS : BugeaudShorey)
    (BSU : BugeaudShoreyUnique) {x : Nat} (pos : 0 < x) :
    (∃ n p, 0 < p ∧ orbit h7 x (n + p) = orbit h7 x n) ↔
    ((∃ e, oddPart x + 7 = 2^e) ∨ oddPart x = 87) := by
  obtain ⟨_, _, co⟩ := decomp x pos
  rw [periodic_iff_chain h7_pos pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ := least_witness (fun k => oddPart (h7 (citer h7 (oddPart x) k)) = 1) hi
    cases j with
    | zero => exact Or.inl ((h7_S co).1 pj)
    | succ j =>
      have cj := citer_odd h7_pos co j
      have e87 := h7_preimage RN BS BSU cj (hmin j (by omega)) pj
      have dv := citer_dvd h7 (oddPart x) j
      rw [e87] at dv
      rcases divisors_87 dv with h | h | h | h
      · exact Or.inl ⟨3, by omega⟩
      · exfalso
        rw [h] at e87
        have c1 : citer h7 3 1 = 15 := by
          show 3 * oddPart (h7 3) = 15
          rw [show h7 3 = 5 by decide, oddPart_odd (by decide)]
        have c2 : citer h7 3 2 = 165 := by
          show citer h7 3 1 * oddPart (h7 (citer h7 3 1)) = 165
          rw [c1, show h7 15 = 11 by decide, oddPart_odd (by decide)]
        rcases j with _ | _ | j
        · simp [citer] at e87
        · rw [c1] at e87; omega
        · have := citer_mono h7_pos (c := 3) (by decide) (show 2 ≤ j + 1 + 1 by omega)
          rw [c2] at this; omega
      · exfalso
        rw [h] at e87
        have c1 : citer h7 29 1 = 261 := by
          show 29 * oddPart (h7 29) = 261
          rw [show h7 29 = 18 by decide, oddPart_val 1 (m := 9) (by decide) (by decide)]
        rcases j with _ | j
        · simp [citer] at e87
        · have := citer_mono h7_pos (c := 29) (by decide) (show 1 ≤ j + 1 by omega)
          rw [c1] at this; omega
      · exact Or.inr h
  · rintro (hS | h87)
    · exact ⟨0, (h7_S co).2 hS⟩
    · refine ⟨1, ?_⟩
      show oddPart (h7 (oddPart x * oddPart (h7 (oddPart x)))) = 1
      rw [h87, show h7 87 = 47 by decide, oddPart_odd (n := 47) (by decide),
        show h7 (87 * 47) = 2^11 by decide, oddPart_two_pow]

/-! ## Generic reduction for `h(x) = (x+c)/2` and the cases `c = 3, 5` -/

/-- Expanding factor `(x+c)/2`. -/
def hlin (c x : Nat) : Nat := (x + c) / 2

theorem hlin_pos {c : Nat} (hc : 0 < c) : Pos (hlin c) := fun x hx => by unfold hlin; omega

theorem hlin_S {c y : Nat} (hc : c % 2 = 1) (hy : y % 2 = 1) :
    oddPart (hlin c y) = 1 ↔ ∃ e, y + c = 2^e := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := oddPart_eq_one (hlin_pos (by omega) y hy) h
    exact ⟨e + 1, by unfold hlin at he; rw [Nat.pow_succ]; omega⟩
  · rintro ⟨e, he⟩
    cases e with
    | zero => simp at he; omega
    | succ e =>
      have : hlin c y = 2^e := by unfold hlin; rw [he, Nat.pow_succ]; omega
      rw [this, oddPart_two_pow]

/-- The data of a one-step preimage: `d + c = 2^(w+1) u` with `u ≥ 3` odd and
`d u + c = 2^(E+1)`. -/
theorem lin_data {c d : Nat} (hc : c % 2 = 1) (hd : d % 2 = 1)
    (nS : oddPart (hlin c d) ≠ 1) (hS : oddPart (hlin c (cstep (hlin c) d)) = 1) :
    ∃ w E u, u % 2 = 1 ∧ 3 ≤ u ∧ d + c = 2^(w+1) * u ∧ d * u + c = 2^(E+1) := by
  have cpos : 0 < c := by omega
  obtain ⟨w, hw, hu⟩ := decomp (hlin c d) (hlin_pos cpos d hd)
  have hcs : cstep (hlin c) d % 2 = 1 := mul_odd hd hu
  obtain ⟨E, hE⟩ := oddPart_eq_one (hlin_pos cpos _ hcs) hS
  refine ⟨w, E, oddPart (hlin c d), hu, by omega, ?_, ?_⟩
  · have : hlin c d * 2 = d + c := by unfold hlin; omega
    rw [Nat.pow_succ, Nat.mul_comm (2^w) 2, Nat.mul_assoc]; omega
  · have hE' : (d * oddPart (hlin c d) + c) / 2 = 2^E := hE
    have hcs' : d * oddPart (hlin c d) % 2 = 1 := hcs
    rw [Nat.pow_succ]; omega

/-- The generalized Ramanujan–Nagell identity behind every preimage. -/
theorem lin_identity {c d w E u : Nat} (h1 : d + c = 2^(w+1) * u) (h2 : d * u + c = 2^(E+1)) :
    (2*d+c)^2 + 4 * c * 2^(w+1) = 4 * 2^(w+1) * 2^(E+1) + c * c := by
  rw [← h2]
  have : 4 * 2^(w+1) * (d * u + c) = 4 * d * (2^(w+1) * u) + 4 * c * 2^(w+1) := by grind
  rw [this, ← h1]; grind

/-- **Generic step.** If `D = c(2^(w+3) − c)` is positive and not exceptional,
`BugeaudShoreyUnique` forces `u = 1`. -/
theorem lin_generic (BSU : BugeaudShoreyUnique) {c d w E u : Nat} (hc : c % 2 = 1)
    (h1 : d + c = 2^(w+1) * u) (h2 : d * u + c = 2^(E+1)) (big : c < 2 * 2^(w+1))
    (n7 : 4 * c * 2^(w+1) - c * c ≠ 7) (n23 : 4 * c * 2^(w+1) - c * c ≠ 23)
    (nk : ∀ k, 4 * c * 2^(w+1) - c * c + 1 ≠ 2^k) : u = 1 := by
  have id := lin_identity h1 h2
  obtain ⟨P, hP⟩ : ∃ P, P = 2^(w+1) := ⟨_, rfl⟩
  rw [← hP] at h1 big n7 n23 nk id
  have cc : c * c < 4 * c * P := by
    have : c * c < c * (2 * P) := Nat.mul_lt_mul_of_pos_left big (by omega)
    grind
  have Dodd : (4 * c * P - c * c) % 2 = 1 := by
    have : c * c % 2 = 1 := mul_odd hc hc
    have : 4 * c * P % 2 = 0 := by
      rw [show 4 * c * P = 2 * (2 * c * P) by grind, Nat.mul_mod_right]
    omega
  have X : (2*d+c)^2 + (4 * c * P - c * c) = 2^((w+1) + 2 + (E+1)) := by
    have e : 2^((w+1) + 2 + (E+1)) = 4 * P * 2^(E+1) := by
      rw [Nat.pow_add, Nat.pow_add, ← hP]; grind
    rw [e]; omega
  have X0 : (2 * P - c)^2 + (4 * c * P - c * c) = 2^(2 * (w+1) + 2) := by
    have e : 2^(2 * (w+1) + 2) = 4 * P * P := by
      rw [Nat.pow_add, Nat.mul_comm 2, Nat.pow_mul, ← hP]; grind
    rw [e]
    obtain ⟨t, ht⟩ : ∃ t, 2 * P = c + t := ⟨2 * P - c, by omega⟩
    rw [show 2 * P - c = t by omega, show 4 * c * P = 2 * c * (c + t) by rw [← ht]; grind,
      show 4 * P * P = (c + t) * (c + t) by rw [← ht]; grind]
    have : 2 * c * (c + t) - c * c = c * c + 2 * c * t := by
      have : 2 * c * (c + t) = c * c + (c * c + 2 * c * t) := by grind
      omega
    rw [this]; grind
  have eq := BSU _ _ _ _ _ Dodd n7 n23 nk X X0
  have : d + c = P := by omega
  rw [this] at h1
  have : P * 1 = P * u := by omega
  exact (Nat.eq_of_mul_eq_mul_left (by rw [hP]; exact Nat.two_pow_pos _) this).symm

theorem pow2_mod16 {k : Nat} (h : 2^k % 16 = 8) : k = 3 := by
  rcases Nat.lt_or_ge k 4 with l | g
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with r | r | r | r <;> subst r <;> simp_all
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    rw [Nat.pow_add] at h; simp at h

/-- For `c ∈ {3, 5}` and `w ≥ 1` the discriminant is not exceptional. -/
theorem lin_nonexc {c w : Nat} (hc : c = 3 ∨ c = 5) (hw : 1 ≤ w) :
    4 * c * 2^(w+1) - c * c ≠ 7 ∧ 4 * c * 2^(w+1) - c * c ≠ 23 ∧
    ∀ k, 4 * c * 2^(w+1) - c * c + 1 ≠ 2^k := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have e : 2^(v+1+1) = 4 * 2^v := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have pv := Nat.two_pow_pos v
  rw [e]
  refine ⟨by rcases hc with rfl | rfl <;> omega, by rcases hc with rfl | rfl <;> omega, ?_⟩
  intro k hk
  have m : (4 * c * (4 * 2^v) - c * c + 1) % 16 = 8 := by
    have : 4 * c * (4 * 2^v) = 16 * (c * 2^v) := by grind
    rcases hc with rfl | rfl <;> omega
  rw [hk] at m
  have := pow2_mod16 m
  subst this
  rcases hc with rfl | rfl <;> omega

/-- **`c = 3`: no exceptional preimage.** Under `BugeaudShorey` (for `D = 15`)
and `BugeaudShoreyUnique`, the orbit of `x > 0` under `x(x+3)/2` is eventually
periodic iff `oddPart x + 3` is a power of two. -/
theorem lin3_classification (BS : BugeaudShorey) (BSU : BugeaudShoreyUnique) {x : Nat}
    (pos : 0 < x) :
    (∃ n p, 0 < p ∧ orbit (hlin 3) x (n + p) = orbit (hlin 3) x n) ↔ ∃ e, oddPart x + 3 = 2^e := by
  obtain ⟨_, _, co⟩ := decomp x pos
  rw [periodic_iff_chain (hlin_pos (c := 3) (by decide)) pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ := least_witness (fun k => oddPart (hlin 3 (citer (hlin 3) (oddPart x) k)) = 1) hi
    cases j with
    | zero => exact (hlin_S (by decide) co).1 pj
    | succ j =>
      exfalso
      have cj := citer_odd (hlin_pos (c := 3) (by decide)) co j
      obtain ⟨w, E, u, hu, u3, h1, h2⟩ := lin_data (c := 3) (by decide) cj (hmin j (by omega)) pj
      rcases w with _ | w
      · have id := lin_identity h1 h2
        have : (2 * citer (hlin 3) (oddPart x) j + 3)^2 + 2^(0+4) = 2^(E+4) + 1 := by
          have : 2^(E+4) = 8 * 2^(E+1) := by rw [show E + 4 = (E+1) + 3 by omega, Nat.pow_add]; omega
          simp at id ⊢; omega
        rcases BS 0 _ _ this with h | h
        · omega
        · simp at h; omega
      · have ne := lin_nonexc (c := 3) (Or.inl rfl) (show 1 ≤ w + 1 by omega)
        have := lin_generic BSU (by decide) h1 h2
          (by have := Nat.two_pow_pos (w+1); rw [Nat.pow_succ]; omega) ne.1 ne.2.1 ne.2.2
        omega
  · intro hS
    exact ⟨0, (hlin_S (by decide) co).2 hS⟩

/-- **`c = 5`: exceptional preimage `1`.** The orbit of `x > 0` under
`x(x+5)/2` is eventually periodic iff `oddPart x + 5` is a power of two or
`oddPart x = 1`. -/
theorem lin5_classification (BS : BugeaudShorey) (BSU : BugeaudShoreyUnique) {x : Nat}
    (pos : 0 < x) :
    (∃ n p, 0 < p ∧ orbit (hlin 5) x (n + p) = orbit (hlin 5) x n) ↔
    ((∃ e, oddPart x + 5 = 2^e) ∨ oddPart x = 1) := by
  obtain ⟨_, _, co⟩ := decomp x pos
  rw [periodic_iff_chain (hlin_pos (c := 5) (by decide)) pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ := least_witness (fun k => oddPart (hlin 5 (citer (hlin 5) (oddPart x) k)) = 1) hi
    cases j with
    | zero => exact Or.inl ((hlin_S (by decide) co).1 pj)
    | succ j =>
      have cj := citer_odd (hlin_pos (c := 5) (by decide)) co j
      obtain ⟨w, E, u, hu, u3, h1, h2⟩ := lin_data (c := 5) (by decide) cj (hmin j (by omega)) pj
      rcases w with _ | w
      · have id := lin_identity h1 h2
        have : (2 * citer (hlin 5) (oddPart x) j + 5)^2 + 2^(0+4) = 2^(E+4) + 1 := by
          have : 2^(E+4) = 8 * 2^(E+1) := by rw [show E + 4 = (E+1) + 3 by omega, Nat.pow_add]; omega
          simp at id ⊢; omega
        rcases BS 0 _ _ this with h | h
        · omega
        · -- 2d + 5 = 7, so the predecessor is 1 and the start divides it
          simp at h
          have d1 : citer (hlin 5) (oddPart x) j = 1 := by omega
          have dv := citer_dvd (hlin 5) (oddPart x) j
          rw [d1] at dv
          exact Or.inr (Nat.eq_one_of_dvd_one dv)
      · exfalso
        have ne := lin_nonexc (c := 5) (Or.inr rfl) (show 1 ≤ w + 1 by omega)
        have := lin_generic BSU (by decide) h1 h2
          (by have := Nat.two_pow_pos (w+1); rw [Nat.pow_succ]; omega) ne.1 ne.2.1 ne.2.2
        omega
  · rintro (hS | h1)
    · exact ⟨0, (hlin_S (by decide) co).2 hS⟩
    · refine ⟨1, ?_⟩
      show oddPart (hlin 5 (oddPart x * oddPart (hlin 5 (oddPart x)))) = 1
      rw [h1, show hlin 5 1 = 3 by decide, oddPart_odd (n := 3) (by decide),
        show hlin 5 (1 * 3) = 2^2 by decide, oddPart_two_pow]

/-! ## Uniform statement for all odd `c` (R14)

A second decision procedure: test membership in `S` before the size bound,
so that only the one-step preimages of `S` need to be bounded (`S` itself is
infinite for `hlin c`). -/

/-- Follow the chain; succeed on a point of `S`, give up above `M`. -/
def preSearch (h : Nat → Nat) (M : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, c => if oddPart (h c) == 1 then true else
      if M < c then false else preSearch h M f (cstep h c)

def decidePre (h : Nat → Nat) (M x : Nat) : Bool := preSearch h M (M + 2) (oddPart x)

theorem preSearch_sound (h : Nat → Nat) (M : Nat) (f c : Nat) (hs : preSearch h M f c = true) :
    ∃ i, oddPart (h (citer h c i)) = 1 := by
  induction f generalizing c with
  | zero => simp [preSearch] at hs
  | succ f ih =>
    unfold preSearch at hs
    split at hs
    · rename_i e; exact ⟨0, by show oddPart (h c) = 1; simpa using e⟩
    · split at hs
      · simp at hs
      · obtain ⟨i, hi⟩ := ih _ hs
        exact ⟨i+1, by rw [← citer_shift]; exact hi⟩

theorem preSearch_complete {h : Nat → Nat} (hp : Pos h) (M : Nat) (j : Nat) :
    ∀ f c, c % 2 = 1 → j < f → oddPart (h (citer h c j)) = 1 →
      (∀ k, k < j → oddPart (h (citer h c k)) ≠ 1) → (∀ k, k < j → citer h c k ≤ M) →
      preSearch h M f c = true := by
  induction j with
  | zero =>
    intro f c _ hf pj _ _
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    change oddPart (h c) = 1 at pj
    unfold preSearch
    simp [pj]
  | succ j ih =>
    intro f c hc hf pj hmin hle
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have n0 := hmin 0 (by omega)
    have c_le : c ≤ M := hle 0 (by omega)
    change oddPart (h c) ≠ 1 at n0
    unfold preSearch
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using n0)),
      ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 c_le))]
    have cs : cstep h c % 2 = 1 := citer_odd hp hc 1
    apply ih f _ cs (by omega)
    · rw [citer_shift]; exact pj
    · intro k hk; rw [citer_shift]; exact hmin (k+1) (by omega)
    · intro k hk; rw [citer_shift]; exact hle (k+1) (by omega)

/-- `decidePre` is correct when every one-step preimage of `S` (an odd `d`
outside `S` whose chain successor lies in `S`) is at most `M`. -/
theorem decidePre_correct {h : Nat → Nat} (hp : Pos h) {M : Nat}
    (fin : ∀ d, d % 2 = 1 → oddPart (h d) ≠ 1 → oddPart (h (cstep h d)) = 1 → d ≤ M)
    {x : Nat} (pos : 0 < x) :
    decidePre h M x = true ↔ ∃ n p, 0 < p ∧ orbit h x (n + p) = orbit h x n := by
  obtain ⟨_, _, co⟩ := decomp x pos
  rw [periodic_iff_chain hp pos, decidePre]
  constructor
  · exact preSearch_sound h M _ _
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ :=
      least_witness (fun k => oddPart (h (citer h (oddPart x) k)) = 1) hi
    cases j with
    | zero => exact preSearch_complete hp M 0 _ _ co (by omega) pj hmin (fun k hk => by omega)
    | succ j =>
      have cj := citer_odd hp co j
      have pre : citer h (oddPart x) j ≤ M :=
        fin _ cj (hmin j (by omega)) pj
      have grow := citer_grows hp co j (fun k hk => hmin k (by omega))
      refine preSearch_complete hp M (j + 1) _ _ co (by omega) pj hmin ?_
      intro k hk
      exact Nat.le_trans (citer_mono hp co (show k ≤ j by omega)) pre

/-- The `w` not covered by `lin_generic`: `D_w = c(2^(w+3) − c)` nonpositive
or exceptional for Bugeaud–Shorey. -/
def Special (c w : Nat) : Prop :=
  ¬ (c < 2 * 2^(w+1) ∧ 4 * c * 2^(w+1) - c * c ≠ 7 ∧ 4 * c * 2^(w+1) - c * c ≠ 23 ∧
    ∀ k, 4 * c * 2^(w+1) - c * c + 1 ≠ 2^k)

/-- Only finitely many `w` are special when `c ≥ 3`: `2^(w+3) ≤ c² + 23`. -/
theorem special_bound {c w : Nat} (hc : c % 2 = 1) (h3 : 3 ≤ c) (hs : Special c w) :
    4 * 2^(w+1) ≤ c * c + 23 := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2^(w+1) := ⟨_, rfl⟩
  rw [← hP]
  unfold Special at hs
  rw [← hP] at hs
  have cc3 : 3 * c ≤ c * c := Nat.mul_le_mul_right c h3
  have Pp : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
  refine Classical.byContradiction fun hbig => ?_
  have hlt : c * c < 4 * P := by omega
  have hcP : c < 2 * P := by
    refine Classical.byContradiction fun hn => ?_
    have : 2 * P * 3 ≤ c * c := by
      have := Nat.mul_le_mul (show 2 * P ≤ c by omega) h3
      omega
    omega
  have c4 : 4 * c * P ≥ 12 * P := by
    have := Nat.mul_le_mul_right P (show 12 ≤ 4 * c by omega)
    rw [Nat.mul_assoc] at this ⊢; omega
  have hD : 4 * c * P - c * c ≥ 8 * P := by omega
  apply hs
  refine ⟨hcP, by omega, by omega, fun k hk => ?_⟩
  -- `D + 1 = 2^k ≥ 8P`, so `4P = 2^(w+3)` divides `2^k`, hence `c² − 1`
  have hk3 : w + 3 ≤ k := by
    refine Classical.byContradiction fun hn => ?_
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) (show k ≤ w + 2 by omega)
    have e : 2^(w+2) = 2 * P := by rw [hP, Nat.pow_succ]; omega
    omega
  have hdv : 4 * P ∣ 2^k := by
    have e0 : 2^(w+3) = 2^(w+1) * 4 := by
      rw [show w + 3 = (w + 1) + 2 by omega, Nat.pow_add]
    have e : 4 * P = 2^(w+3) := by rw [e0, hP, Nat.mul_comm]
    rw [e]; exact Nat.pow_dvd_pow 2 hk3
  have hsum : 4 * c * P = 2^k + (c * c - 1) := by
    have : 1 ≤ c * c := by omega
    omega
  have hdv2 : 4 * P ∣ c * c - 1 := by
    have h1 : 4 * P ∣ 4 * c * P := ⟨c, Nat.mul_right_comm 4 c P⟩
    rw [hsum] at h1
    exact (Nat.dvd_add_right hdv).1 h1
  have := Nat.le_of_dvd (by omega) hdv2
  omega

/-- **R14, uniform form.** For every odd `c ≥ 3`, under `BugeaudShoreyUnique`,
eventual periodicity for `T x = x(x+c)/2` is decided by `decidePre (hlin c) M`
as soon as the preimage equations at the finitely many special `w`
(`2^(w+3) ≤ c² + 23`) have their solutions `d` bounded by `M`. -/
theorem lin_uniform (BSU : BugeaudShoreyUnique) {c M : Nat} (hc : c % 2 = 1) (h3 : 3 ≤ c)
    (H : ∀ d w E u, 4 * 2^(w+1) ≤ c * c + 23 → u % 2 = 1 → 3 ≤ u →
      d + c = 2^(w+1) * u → d * u + c = 2^(E+1) → d ≤ M)
    {x : Nat} (pos : 0 < x) :
    decidePre (hlin c) M x = true ↔
      ∃ n p, 0 < p ∧ orbit (hlin c) x (n + p) = orbit (hlin c) x n := by
  apply decidePre_correct (hlin_pos (by omega)) _ pos
  intro d hd nS hS
  obtain ⟨w, E, u, hu, u3, h1, h2⟩ := lin_data hc hd nS hS
  by_cases hs : Special c w
  · exact H d w E u (special_bound hc h3 hs) hu u3 h1 h2
  · unfold Special at hs
    have hs' := Classical.not_not.1 hs
    obtain ⟨big, n7, n23, nk⟩ := hs'
    have := lin_generic BSU hc h1 h2 big n7 n23 nk
    omega

/-! ## A degree-2 single-root chain map: `h y = ((y+1)/2)²` (R16)

`T x = x(x+1)²/4` on odd `x`. Here `S = {y : y + 1 = 2^j}`, and a one-step
preimage `d = 2^W·v − 1` (`v` odd, `v ≥ 3`) needs `2^W·v³ − v² + 1 = 2^n`.
Equivalently `v³ − oddPart(v² − 1)` is a power of two. Numerically
there is no solution with `v < 10^9`
(see COMPUTABILITY.md); `SquarePre` names the statement. -/

def hsq (y : Nat) : Nat := ((y + 1) / 2)^2

theorem hsq_pos : Pos hsq := fun x hx => by
  unfold hsq
  exact Nat.pow_pos (by omega)

theorem oddPart_sq {y : Nat} (pos : 0 < y) : oddPart (y^2) = (oddPart y)^2 := by
  obtain ⟨e, he, ho⟩ := decomp y pos
  generalize oddPart y = o at he ho
  subst he
  have h1 : (2^e * o)^2 = o * (o * 2^(e + e)) := by rw [Nat.pow_add]; grind
  rw [h1, oddPart_mul ho, oddPart_mul ho, oddPart_two_pow, Nat.mul_one, Nat.pow_two]

/-- No one-step preimage of `S`: `2^W·v³ + 1 = v² + 2^n` has no solution with
`W ≥ 1` and odd `v ≥ 3`. -/
def SquarePre : Prop :=
  ∀ W v n, 1 ≤ W → v % 2 = 1 → 3 ≤ v → 2^W * v^3 + 1 ≠ v^2 + 2^n

theorem sq_pre {d : Nat} (hd : d % 2 = 1) (nS : oddPart (hsq d) ≠ 1)
    (hS : oddPart (hsq (cstep hsq d)) = 1) :
    ∃ W v n, 1 ≤ W ∧ v % 2 = 1 ∧ 3 ≤ v ∧ 2^W * v^3 + 1 = v^2 + 2^n := by
  have qpos : 0 < (d + 1) / 2 := by omega
  obtain ⟨a, ha, hv⟩ := decomp _ qpos
  generalize hvv : oddPart ((d + 1) / 2) = v at ha hv
  have h1 : oddPart (hsq d) = v^2 := by
    unfold hsq; rw [oddPart_sq qpos, hvv]
  rw [h1] at nS
  have v3 : 3 ≤ v := by
    have : v ≠ 1 := fun e => nS (by rw [e])
    omega
  have hc : cstep hsq d = d * v^2 := by unfold cstep; rw [h1]
  rw [hc] at hS
  have dv : d * v^2 % 2 = 1 := mul_odd hd (by rw [Nat.pow_two]; exact mul_odd hv hv)
  have rpos : 0 < (d * v^2 + 1) / 2 := by omega
  unfold hsq at hS
  rw [oddPart_sq rpos, Nat.pow_two] at hS
  have o1 := Nat.eq_one_of_mul_eq_one_right hS
  obtain ⟨b, hb⟩ := oddPart_eq_one rpos o1
  refine ⟨a + 1, v, b + 1, by omega, hv, v3, ?_⟩
  have e1 : d + 1 = 2^(a+1) * v := by
    have : 2^(a+1) * v = 2 * (2^a * v) := by rw [Nat.pow_succ]; grind
    omega
  have e2 : d * v^2 + 1 = 2^(b+1) := by
    have : 2^(b+1) = 2 * 2^b := by rw [Nat.pow_succ]; omega
    omega
  have e3 : (d + 1) * v^2 = 2^(a+1) * v^3 := by rw [e1]; grind
  rw [Nat.add_mul, Nat.one_mul] at e3
  omega

/-- **R16.** Under `SquarePre`, the orbit of `x > 0` under `x ↦ x(x+1)²/4`
(odd `x`), `x ↦ x/2` (even `x`) is eventually periodic iff `oddPart x + 1`
is a power of two. -/
theorem sq_classification (H : SquarePre) {x : Nat} (pos : 0 < x) :
    (∃ n p, 0 < p ∧ orbit hsq x (n + p) = orbit hsq x n) ↔
      ∃ e, oddPart x + 1 = 2^e := by
  rw [← decidePre_correct hsq_pos (M := 0) _ pos]
  · obtain ⟨_, _, co⟩ := decomp x pos
    have opos : 0 < oddPart x := by omega
    have qpos : 0 < (oddPart x + 1) / 2 := by omega
    have key : oddPart (hsq (oddPart x)) = 1 ↔ ∃ e, oddPart x + 1 = 2^e := by
      unfold hsq
      rw [oddPart_sq qpos, Nat.pow_two]
      constructor
      · intro h
        obtain ⟨e, he⟩ := oddPart_eq_one qpos (Nat.eq_one_of_mul_eq_one_right h)
        exact ⟨e + 1, by rw [Nat.pow_succ]; omega⟩
      · rintro ⟨e, he⟩
        cases e with
        | zero => simp at he; omega
        | succ e =>
          rw [show (oddPart x + 1) / 2 = 2^e by rw [he, Nat.pow_succ]; omega,
            oddPart_two_pow]
    rw [← key]
    unfold decidePre preSearch
    by_cases h : oddPart (hsq (oddPart x)) = 1
    · simp [h]
    · simp [h]; omega
  · intro d hd nS hS
    obtain ⟨W, v, n, hW, hv, v3, e⟩ := sq_pre hd nS hS
    exact absurd e (H W v n hW hv v3)

/-! ## All exponents: `h y = ((y+1)/2)^n`

The same preimage analysis for every `n ≥ 1`. A one-step preimage
`d = 2^W·v − 1` of `S` needs `2^W·v^(n+1) + 1 = v^n + 2^N`, i.e.
`v^(n+1) − oddPart(v^n − 1)` is a power of two. For `n = 1` (the triangular
map) `v = 3` is a solution (`d = 5`); for `2 ≤ n ≤ 10` none is known
(scripts/polymaps_powers.py). `PowPre n` names the statement. -/

def hpow (n y : Nat) : Nat := ((y + 1) / 2)^n

theorem hpow_pos (n : Nat) : Pos (hpow n) := fun x hx => by
  unfold hpow
  exact Nat.pow_pos (by omega)

theorem odd_pow {o : Nat} (ho : o % 2 = 1) (n : Nat) : o^n % 2 = 1 := by
  rw [Nat.pow_mod, ho, Nat.one_pow]

theorem oddPart_pow {y : Nat} (pos : 0 < y) (n : Nat) : oddPart (y^n) = (oddPart y)^n := by
  obtain ⟨e, he, ho⟩ := decomp y pos
  generalize oddPart y = o at he ho
  subst he
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm, oddPart_mul (odd_pow ho n), oddPart_two_pow,
    Nat.mul_one]

theorem pow_eq_one_of {a n : Nat} (hn : 1 ≤ n) (h : a^n = 1) : a = 1 := by
  rcases Nat.lt_trichotomy a 1 with l | e | g
  · have : a = 0 := by omega
    subst this; rw [Nat.zero_pow (by omega)] at h; omega
  · exact e
  · have := Nat.one_lt_pow (by omega : n ≠ 0) g; omega

/-- No one-step preimage of `S` for `hpow n`. False for `n = 1`. -/
def PowPre (n : Nat) : Prop :=
  ∀ W v N, 1 ≤ W → v % 2 = 1 → 3 ≤ v → 2^W * v^(n+1) + 1 ≠ v^n + 2^N

theorem pow_pre {n d : Nat} (hn : 1 ≤ n) (hd : d % 2 = 1) (nS : oddPart (hpow n d) ≠ 1)
    (hS : oddPart (hpow n (cstep (hpow n) d)) = 1) :
    ∃ W v N, 1 ≤ W ∧ v % 2 = 1 ∧ 3 ≤ v ∧ 2^W * v^(n+1) + 1 = v^n + 2^N := by
  have qpos : 0 < (d + 1) / 2 := by omega
  obtain ⟨a, ha, hv⟩ := decomp _ qpos
  generalize hvv : oddPart ((d + 1) / 2) = v at ha hv
  have h1 : oddPart (hpow n d) = v^n := by
    unfold hpow; rw [oddPart_pow qpos, hvv]
  rw [h1] at nS
  have v3 : 3 ≤ v := by
    have : v ≠ 1 := fun e => nS (by rw [e, Nat.one_pow])
    omega
  have hc : cstep (hpow n) d = d * v^n := by unfold cstep; rw [h1]
  rw [hc] at hS
  have dv : d * v^n % 2 = 1 := mul_odd hd (odd_pow hv n)
  have rpos : 0 < (d * v^n + 1) / 2 := by omega
  unfold hpow at hS
  rw [oddPart_pow rpos] at hS
  have o1 := pow_eq_one_of hn hS
  obtain ⟨b, hb⟩ := oddPart_eq_one rpos o1
  refine ⟨a + 1, v, b + 1, by omega, hv, v3, ?_⟩
  have e1 : d + 1 = 2^(a+1) * v := by
    have : 2^(a+1) * v = 2 * (2^a * v) := by rw [Nat.pow_succ]; grind
    omega
  have e2 : d * v^n + 1 = 2^(b+1) := by
    have : 2^(b+1) = 2 * 2^b := by rw [Nat.pow_succ]; omega
    omega
  have e3 : (d + 1) * v^n = 2^(a+1) * v^(n+1) := by rw [e1, Nat.pow_succ]; grind
  rw [Nat.add_mul, Nat.one_mul] at e3
  omega

/-- Under `PowPre n` (`n ≥ 1`), the orbit of `x > 0` under
`x ↦ x·((x+1)/2)^n` (odd `x`), `x ↦ x/2` (even `x`) is eventually periodic
iff `oddPart x + 1` is a power of two. -/
theorem pow_classification {n : Nat} (hn : 1 ≤ n) (H : PowPre n) {x : Nat} (pos : 0 < x) :
    (∃ k p, 0 < p ∧ orbit (hpow n) x (k + p) = orbit (hpow n) x k) ↔
      ∃ e, oddPart x + 1 = 2^e := by
  rw [← decidePre_correct (hpow_pos n) (M := 0) _ pos]
  · obtain ⟨_, _, co⟩ := decomp x pos
    have qpos : 0 < (oddPart x + 1) / 2 := by omega
    have key : oddPart (hpow n (oddPart x)) = 1 ↔ ∃ e, oddPart x + 1 = 2^e := by
      unfold hpow
      rw [oddPart_pow qpos]
      constructor
      · intro h
        obtain ⟨e, he⟩ := oddPart_eq_one qpos (pow_eq_one_of hn h)
        exact ⟨e + 1, by rw [Nat.pow_succ]; omega⟩
      · rintro ⟨e, he⟩
        cases e with
        | zero => simp at he; omega
        | succ e =>
          rw [show (oddPart x + 1) / 2 = 2^e by rw [he, Nat.pow_succ]; omega,
            oddPart_two_pow, Nat.one_pow]
    rw [← key]
    unfold decidePre preSearch
    by_cases h : oddPart (hpow n (oddPart x)) = 1
    · simp [h]
    · simp [h]; omega
  · intro d hd nS hS
    obtain ⟨W, v, N, hW, hv, v3, e⟩ := pow_pre hn hd nS hS
    exact absurd e (H W v N hW hv v3)

/-- `PowPre 1` fails (`v = 3`, `W = 1`: `d = 5`, `5·3 + 1 = 16`), matching the
exceptional preimage `5` of the triangular map. -/
theorem not_powPre_one : ¬ PowPre 1 := fun H => H 1 3 4 (by decide) (by decide) (by decide) rfl

/-- `PowPre 2` is `SquarePre`. -/
theorem powPre_two : PowPre 2 ↔ SquarePre := Iff.rfl

end Collatz.Polymaps
