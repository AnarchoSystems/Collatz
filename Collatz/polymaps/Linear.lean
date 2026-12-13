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

end Collatz.Polymaps
