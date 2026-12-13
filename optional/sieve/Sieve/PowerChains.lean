import Mathlib
import Collatz.polymaps.Linear

/-! # Power chain maps and Wieferich primes (R18)

`Collatz.Polymaps.PowPre n` says that `2^W·v^(n+1) + 1 = v^n + 2^N` has no
solution with `W ≥ 1` and odd `v ≥ 3`. Under it, `pow_classification`
classifies the chain map `x ↦ x·((x+1)/2)^n`. Here we show by lifting the
exponent that for `n ≥ 2` every solution has a **Wieferich** prime factor
(`p² ∣ 2^(p−1) − 1`).

The equation gives `2^N − 1 = v^n·(2^W·v − 1)`, so `v^n ∣ 2^N − 1`, and
`2^N < v^(2n+1)`. For a non-Wieferich prime `p ∣ v`, lifting the exponent
applied to `x = 2^(p−1)` gives `p^(n·e − 1) ∣ N` with `e = v_p(v)`, so
`v^(n−1) ∣ N` when no prime factor is Wieferich. Then
`2^(v^(n−1)) < v^(2n+1)`, which leaves finitely many cases, and these are
checked directly.

Main result: `Collatz.Polymaps.wieferich_of_sol`.
-/

namespace Collatz.Polymaps

/-- Lifting the exponent at a non-Wieferich odd prime. -/
theorem lte_step {p k N : ℕ} (hp : p.Prime) (hodd : Odd p) (hW : ¬ p^2 ∣ 2^(p-1) - 1)
    (hk : p^(k+1) ∣ 2^N - 1) : p^k ∣ N := by
  set x := 2^(p-1) with hxdef
  have hx1 : p ∣ x - 1 := by
    have h := Nat.ModEq.pow_card_sub_one_eq_one hp (n := 2)
      (by rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
          intro h; have := Nat.le_of_dvd (by decide) h
          have := hp.two_le; interval_cases p; exact absurd hodd (by decide))
    exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp h.symm
  have hxp : ¬ p ∣ x := by
    intro h
    have := hp.dvd_of_dvd_pow h
    have := Nat.le_of_dvd (by decide) this
    have := hp.two_le; interval_cases p; exact absurd hodd (by decide)
  have L := Nat.emultiplicity_pow_sub_pow hp hodd (y := 1) hx1 hxp N
  rw [one_pow] at L
  have e1 : emultiplicity p (x - 1) = ((1 : ℕ) : ℕ∞) :=
    emultiplicity_eq_coe.2 ⟨by simpa using hx1, by simpa using hW⟩
  have dvd : p^(k+1) ∣ x^N - 1 := by
    refine hk.trans ?_
    have : x^N = (2^N)^(p-1) := by rw [hxdef, ← pow_mul, ← pow_mul, mul_comm]
    rw [this]
    exact Nat.sub_one_dvd_pow_sub_one (2^N) (p-1)
  by_contra hn
  rw [← emultiplicity_lt_iff_not_dvd] at hn
  have := le_emultiplicity_of_pow_dvd dvd
  rw [L, e1] at this
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hn)
  rw [← hj] at hn this
  norm_cast at hn this
  omega

/-- Elementary consequences of a solution. -/
theorem sol_facts {n W v N : ℕ} (hn : 1 ≤ n) (hv : 3 ≤ v) (hW : 1 ≤ W)
    (e : 2^W * v^(n+1) + 1 = v^n + 2^N) :
    2^W < v^n ∧ v^n ∣ 2^N - 1 ∧ 2^N < v^(2*n+1) ∧ 0 < N := by
  have B1 : 1 ≤ v^n := Nat.one_le_pow _ _ (by omega)
  have T1 : 2 ≤ 2^W := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^W := Nat.pow_le_pow_right (by norm_num) hW
  have Asplit : 2^W * v^(n+1) = 2^W * v^n * v := by ring
  have big : 3 * (2^W * v^n) ≤ 2^W * v^(n+1) := by
    rw [Asplit]; nlinarith [Nat.mul_le_mul_left (2^W * v^n) hv]
  have hWN : W ≤ N := by
    by_contra h
    have : 2^N < 2^W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    nlinarith [Nat.mul_le_mul B1 T1]
  have dW : 2^W ∣ v^n - 1 := by
    have h1 : v^n - 1 = 2^W * v^(n+1) - 2^N := by omega
    rw [h1]
    exact Nat.dvd_sub (dvd_mul_right _ _) (Nat.pow_dvd_pow 2 hWN)
  have lt1 : 2^W < v^n := by
    have hp : 0 < v^n - 1 := by
      have := Nat.le_self_pow (by omega : n ≠ 0) v
      omega
    have := Nat.le_of_dvd hp dW
    omega
  refine ⟨lt1, ?_, ?_, ?_⟩
  · refine ⟨2^W * v - 1, ?_⟩
    have m : v^n * (2^W * v) = 2^W * v^(n+1) := by ring
    rw [Nat.mul_sub_one, m]
    omega
  · have : 2^N ≤ 2^W * v^(n+1) := by omega
    calc 2^N ≤ 2^W * v^(n+1) := this
      _ < v^n * v^(n+1) := Nat.mul_lt_mul_of_pos_right lt1 (by positivity)
      _ = v^(2*n+1) := by ring
  · by_contra h0
    have : N = 0 := by omega
    subst this
    simp at e
    nlinarith [Nat.mul_le_mul B1 T1]

/-- Without Wieferich prime factors, `v^(n−1)` divides `N`. -/
theorem pow_dvd_exp {n v N : ℕ} (hv : v % 2 = 1) (hN : 0 < N)
    (hNW : ∀ p, p.Prime → p ∣ v → ¬ p^2 ∣ 2^(p-1) - 1) (hd : v^n ∣ 2^N - 1) :
    v^(n-1) ∣ N := by
  have v0 : v ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ v0) (by omega)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases he : v.factorization p = 0
  · rw [he]; simp
  have hmem : p ∈ v.primeFactors := Finsupp.mem_support_iff.mpr he
  have hp := Nat.prime_of_mem_primeFactors hmem
  have hpv := Nat.dvd_of_mem_primeFactors hmem
  have hodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · subst h; omega
    · exact h
  set e := v.factorization p
  have pe : p^e ∣ v := Nat.ordProj_dvd v p
  have pne : p^(n*e) ∣ 2^N - 1 := by
    rw [mul_comm, pow_mul]
    exact (pow_dvd_pow_of_dvd pe n).trans hd
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · subst hn0; simp
  have : n*e = (n*e - 1) + 1 := by
    have : 1 ≤ n*e := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [this] at pne
  have := lte_step hp hodd (hNW p hp hpv) pne
  have := (hp.pow_dvd_iff_le_factorization (by omega)).mp this
  have : (n - 1) * e = n * e - e := Nat.sub_one_mul n e
  have : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he
  omega

theorem three_pow_ge : ∀ m, 2*m + 9 ≤ 3^(m+2)
  | 0 => by norm_num
  | m + 1 => by
    have := three_pow_ge m
    rw [pow_succ]; omega

theorem pow5_lt : ∀ v, 23 ≤ v → v^5 < 2^v := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ v hv ih =>
    rw [show 2^(v+1) = 2 * 2^v by ring]
    have : (v+1)^5 ≤ 2 * v^5 := by
      have h4 : 23 * v^4 ≤ v^5 := by
        rw [pow_succ v 4]; nlinarith [Nat.zero_le (v^4)]
      nlinarith [pow_pos (show 0 < v by omega) 3, pow_pos (show 0 < v by omega) 2]
    omega

theorem fin2 : ∀ v : Fin 22, ∀ N : Fin 22, ∀ W : Fin 9, 3 ≤ v.val → v.val % 2 = 1 →
    2^W.val * v.val^3 + 1 ≠ v.val^2 + 2^N.val := by decide

theorem fin3 : ∀ v : Fin 6, ∀ N : Fin 17, ∀ W : Fin 7, 3 ≤ v.val → v.val % 2 = 1 →
    2^W.val * v.val^4 + 1 ≠ v.val^3 + 2^N.val := by decide

/-- **R18.** For `n ≥ 2`, every solution of `2^W·v^(n+1) + 1 = v^n + 2^N`
(`W ≥ 1`, odd `v ≥ 3`) has a Wieferich prime factor: `p ∣ v` prime with
`p² ∣ 2^(p−1) − 1`. So `PowPre n` can only fail through Wieferich primes
(the known ones are 1093 and 3511; see COMPUTABILITY.md for why they do
not suffice). -/
theorem wieferich_of_sol {n W v N : ℕ} (hn : 2 ≤ n) (hW : 1 ≤ W) (hv2 : v % 2 = 1)
    (hv : 3 ≤ v) (e : 2^W * v^(n+1) + 1 = v^n + 2^N) :
    ∃ p, p.Prime ∧ p ∣ v ∧ p^2 ∣ 2^(p-1) - 1 := by
  by_contra H
  push Not at H
  obtain ⟨lW, hd, lN, hN⟩ := sol_facts (by omega) hv hW e
  have dv := pow_dvd_exp hv2 hN H hd
  have le1 : v^(n-1) ≤ N := Nat.le_of_dvd hN dv
  -- N < v(2n+1)
  have lv : v^(2*n+1) < 2^(v*(2*n+1)) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by omega)
  have lN2 : N < v*(2*n+1) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lN.trans lv)
  have split : v^(n-1) = v * v^(n-2) := by
    rw [← pow_succ']; congr 1; omega
  have small : v^(n-2) < 2*n+1 := by
    rw [split] at le1
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt le1 lN2)
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · -- n = 2
    have vN : v ≤ N := by simpa using le1
    have v22 : v < 22 := by
      by_contra h
      by_cases h22 : v = 22
      · omega
      have := pow5_lt v (by omega)
      have : 2^v ≤ 2^N := Nat.pow_le_pow_right (by norm_num) vN
      have : v^(2*2+1) = v^5 := by norm_num
      omega
    have N22 : N < 22 := by
      have : 2^N < 2^22 := lt_of_lt_of_le lN
        (calc v^(2*2+1) ≤ 21^(2*2+1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ 2^22 := by norm_num)
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have W9 : W < 9 := by
      have : 2^W < 2^9 := lt_of_lt_of_le lW
        (calc v^2 ≤ 21^2 := Nat.pow_le_pow_left (by omega) _
          _ ≤ 2^9 := by norm_num)
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    exact fin2 ⟨v, v22⟩ ⟨N, N22⟩ ⟨W, W9⟩ hv hv2 e
  · -- n = 3
    have v6 : v < 6 := by
      have : v < 7 := by simpa using small
      by_contra h
      have : v = 6 := by omega
      omega
    have N17 : N < 17 := by
      have : 2^N < 2^17 := lt_of_lt_of_le lN
        (calc v^(2*3+1) ≤ 5^(2*3+1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ 2^17 := by norm_num)
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    have W7 : W < 7 := by
      have : 2^W < 2^7 := lt_of_lt_of_le lW
        (calc v^3 ≤ 5^3 := Nat.pow_le_pow_left (by omega) _
          _ ≤ 2^7 := by norm_num)
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    exact fin3 ⟨v, v6⟩ ⟨N, N17⟩ ⟨W, W7⟩ hv hv2 e
  · -- n ≥ 4
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have h1 := three_pow_ge m
    have h2 : 3^(m+2) ≤ v^(m+2) := Nat.pow_le_pow_left hv _
    have : m + 4 - 2 = m + 2 := by omega
    rw [this] at small
    omega

/-- Corollary in terms of `PowPre`: it holds as soon as no odd `v ≥ 3`
with a Wieferich prime factor solves the equation. -/
theorem powPre_of_wieferich {n : ℕ} (hn : 2 ≤ n)
    (H : ∀ W v N, 1 ≤ W → v % 2 = 1 → 3 ≤ v → (∃ p, p.Prime ∧ p ∣ v ∧ p^2 ∣ 2^(p-1) - 1) →
      2^W * v^(n+1) + 1 ≠ v^n + 2^N) :
    PowPre n :=
  fun W v N hW hv2 hv e => H W v N hW hv2 hv (wieferich_of_sol hn hW hv2 hv e) e

/-- The hypothesis `n ≥ 2` is needed: for `n = 1`, `v = 3` solves the
equation (`2·9 + 1 = 3 + 16`) and `3` is not a Wieferich prime. -/
theorem n_one_needed : 2^1 * 3^(1+1) + 1 = 3^1 + 2^4 ∧ ¬ (3^2 ∣ 2^(3-1) - 1) := by decide

end Collatz.Polymaps
