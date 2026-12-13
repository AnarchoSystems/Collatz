import Collatz.Census

/-! Finite ingredients of Lagarias's cycle count (Acta Arith. 1990, Thm 3.3)
in repository notation: fixed-weight injectivity of the correction, and
the reduced realization of a single word as a primitive T_b cycle with
b = D/gcd(D,C). The counting itself (pigeonhole over divisors of D)
needs Finset and lives in optional/sieve/Sieve/Fiber.lean. -/
namespace Collatz.Fiber
open Progressions Family Pump

/-- Lagarias Cor. 2.1a (Böhm–Sontacchi): at fixed length and weight the
correction determines the word. The last-step parity recovers the first
bit. -/
theorem correction_inj : ∀ {w w' : List Bool}, w.length = w'.length → count w = count w' →
    Family.correction w = Family.correction w' → w = w'
  | [], [], _, _, _ => rfl
  | [], _::_, l, _, _ => by simp at l
  | _::_, [], l, _, _ => by simp at l
  | h::w, h'::w', l, c, e => by
    simp only [List.length_cons, Nat.succ.injEq] at l
    simp only [count, Family.correction] at c e
    have o := odd_pow (count w)
    have o' := odd_pow (count w')
    have hh : h = h' := by
      cases h <;> cases h' <;> simp at e c ⊢ <;> omega
    subst hh
    have cw : count w = count w' := by omega
    rw [correction_inj l cw (by rw [cw] at e; omega)]

theorem trace_run {b : Nat} (w : List Bool) : ∀ {x y : Nat}, trace b x w y → runB b x w.length = y := by
  induction w with
  | nil => intro x y h; exact h
  | cons h w ih => intro x y t; exact ih t.2

/-- **Reduced realization.** A word of length t and weight a with
2^t = 3^a + D, D odd, is the parity word of the start x = C/g of a
primitive T_b cycle, b = D/g, g = gcd(D,C). If (3L+1)D ≤ 3^a and a > 0,
every orbit value exceeds L·b. -/
theorem realize_reduced {D L : Nat} (w : List Bool) (eD : 2^w.length = 3^count w + D)
    (oD : D%2 = 1) :
    let g := Nat.gcd D (Family.correction w)
    let b := D/g
    let x := Family.correction w/g
    b ∣ D ∧ b%2 = 1 ∧ 0 < b ∧ x.Coprime b ∧ trace b x w x ∧ runB b x w.length = x ∧
      (0 < count w → (3*L+1)*D ≤ 3^count w → ∀ k, L*b < runB b x k) := by
  intro g b x
  have D0 : 0 < D := by omega
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ D0
  have gD : g ∣ D := Nat.gcd_dvd_left _ _
  have gC : g ∣ Family.correction w := Nat.gcd_dvd_right _ _
  have eb : g*b = D := Nat.mul_div_cancel' gD
  have ex : g*x = Family.correction w := Nat.mul_div_cancel' gC
  have bD : b ∣ D := ⟨g, by rw [← eb, Nat.mul_comm]⟩
  have ob : b%2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with e|e
    · have : D%2 = 0 := by rw [← eb, Nat.mul_mod, e]; simp
      omega
    · exact e
  have b0 : 0 < b := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at eb; omega)
  have cop : x.Coprime b := by
    have := Nat.coprime_div_gcd_div_gcd (m := Family.correction w) (n := D) (Nat.gcd_pos_of_pos_right _ D0)
    rwa [Nat.gcd_comm] at this
  have tr : trace b x w x := by
    apply realize ob
    have : g*(2^w.length*x) = g*(3^count w*x + b*Family.correction w) := by
      rw [eD]
      have : g*((3^count w + D)*x) = 3^count w*(g*x) + D*(g*x) := by
        rw [Nat.add_mul, Nat.mul_add]; ac_rfl
      rw [this, ex, ← eb]
      have : g*(3^count w*x + b*Family.correction w) = 3^count w*(g*x) + (g*b)*Family.correction w := by
        rw [Nat.mul_add]; ac_rfl
      rw [this, ex]
    exact Nat.eq_of_mul_eq_mul_left g0 this
  refine ⟨bD, ob, b0, cop, tr, trace_run w tr, fun pa small => ?_⟩
  apply high_cycle ob b0 w pa tr
  rw [eD, Nat.mul_add]
  have e : (3*L+2)*3^count w = (3*L+1)*3^count w + 3^count w := by
    rw [show 3*L+2 = (3*L+1)+1 by omega, Nat.add_mul, Nat.one_mul]
  rw [e]
  exact Nat.add_le_add_left small _

end Collatz.Fiber
