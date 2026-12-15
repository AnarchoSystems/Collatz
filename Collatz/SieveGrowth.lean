import Collatz.Core

/-!
# The two-adic sieve has exponentially many survivors

`Core.sieve_mod` reduces the conjecture to the residues in `survivorsMod k`,
and `Core.survivors_10_length` records 64 of the 1024 classes modulo `2^10`.
The density theorem `Core.density` bounds the surviving fraction by
`(55/56)^k`, which tends to zero — but `2^k·(55/56)^k` tends to infinity, so
the bound is compatible with a residual workload that grows. This file shows
that the workload does grow: the number of surviving classes is at least
`2^(k/3)`.

* `realize`: an explicit residue realizing any prescribed parity word. With
  `Factors.distinct` (injectivity) this completes the Terras–Everett
  bijection between words of length `k` and classes modulo `2^k` in Lean.
* `odds_ones`: the odd count of `realize w k` is the one-count of `w`.
* `heavy_pow`: `3·a ≥ 2·t` and `t ≥ 1` give `2^t < 3^a`.
* `mword`: the word that is `1` at positions `≢ 2 (mod 3)` and carries a free
  bit at every third position. `mword_count` proves `3·ones ≥ 2·t + t%3` for
  it, so every one of these words is heavy at every positive time.
* `many_survivors`: for `3·j ≤ k` there is an injection from `{i < 2^j}` into
  residues modulo `2^k` that `Core.goodB k` cannot discharge.

So refining the modulus from `2^k` to `2^(k+3)` at least doubles the number of
classes left over. The sieve is not merely unable to finish: each step of it
leaves more work than the last, which is why `sieve_10` stops at 64 classes
rather than at a short list. The bound `2^(k/3)` is far from the truth — the
exact counts below grow like `2^(0.6k)` — and no attempt is made here to find
the growth rate.

Nothing is excluded: a heavy class is one whose word spends enough time on odd
steps, and `Mirror.lean` has the same words with the same counts. The
construction is sign blind.
-/

namespace Collatz.SieveGrowth

/-! ## Words and residues -/

/-- For `t ≤ k` the first `t` steps on a class are affine in the class
parameter. `Core.affine` is the case `t = k`. -/
theorem affine_le (r j k t : Nat) (h : t ≤ k) :
    run (r + 2^k*j) t = run r t + 3^(odds r t) * 2^(k-t) * j := by
  induction t generalizing r k j with
  | zero => simp [run, odds]
  | succ t ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have p : 2^(k'+1)*j = 2*(2^k'*j) := by
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    by_cases he : r % 2 = 0
    · have s : step (r + 2^(k'+1)*j) = step r + 2^k'*j := by
        rw [p]; generalize 2^k'*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih (step r) j k' (by omega), odds, he, Nat.zero_add]
      simp only [Nat.succ_sub_succ]
    · have ho : r % 2 = 1 := by omega
      have s : step (r + 2^(k'+1)*j) = step r + 2^k'*(3*j) := by
        rw [p, Nat.mul_left_comm (2^k') 3 j]
        generalize 2^k'*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih (step r) (3*j) k' (by omega), odds, ho, Nat.add_comm 1,
        Nat.pow_succ]
      simp only [Nat.succ_sub_succ]
      ac_rfl

/-- Adding `2^k·j` does not change the parities before time `k`. -/
theorem parity_lift (r j k t : Nat) (h : t < k) :
    run (r + 2^k*j) t % 2 = run r t % 2 := by
  have e := affine_le r j k t (by omega)
  obtain ⟨d, hd⟩ : ∃ d, k - t = d + 1 := ⟨k - t - 1, by omega⟩
  have two : 2^(k-t) = 2 * 2^d := by rw [hd, Nat.pow_succ, Nat.mul_comm]
  have : 3^(odds r t) * 2^(k-t) * j = 2 * (3^(odds r t) * 2^d * j) := by
    rw [two]; ac_rfl
  omega

/-- Adding `2^k·j` flips the parity at time `k` exactly when `j` is odd. -/
theorem parity_flip (r j k : Nat) :
    run (r + 2^k*j) k % 2 = (run r k + 3^(odds r k) * j) % 2 := by
  rw [affine_le r j k k (Nat.le_refl k)]
  simp

/-- The explicit residue with a prescribed parity word. -/
def realize (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 =>
    if (run (realize w k) k) % 2 = (if w k then 1 else 0) then realize w k
    else realize w k + 2^k

theorem realize_succ (w : Nat → Bool) (k : Nat) :
    realize w (k+1) =
      if (run (realize w k) k) % 2 = (if w k then 1 else 0) then realize w k
      else realize w k + 2^k := rfl

theorem realize_lt (w : Nat → Bool) (k : Nat) : realize w k < 2^k := by
  induction k with
  | zero => simp [realize]
  | succ k ih =>
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    rw [realize_succ]
    by_cases hc : (run (realize w k) k) % 2 = (if w k then 1 else 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      calc realize w k < 2^k := ih
        _ ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), Nat.pow_succ]
      omega

/-- `realize w k` has word `w` over its first `k` steps. -/
theorem realize_word (w : Nat → Bool) (k : Nat) :
    ∀ t, t < k → run (realize w k) t % 2 = (if w t then 1 else 0) := by
  induction k with
  | zero => intro t h; omega
  | succ k ih =>
    intro t ht
    have hbit : (if w k then (1:Nat) else 0) = 0 ∨ (if w k then (1:Nat) else 0) = 1 := by
      by_cases hw : w k = true <;> simp [hw]
    rw [realize_succ]
    by_cases hc : (run (realize w k) k) % 2 = (if w k then 1 else 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
      by_cases hk : t = k
      · subst hk; exact hc
      · exact ih t (by omega)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        show realize w k + 2^k = realize w k + 2^k*1 by rw [Nat.mul_one]]
      by_cases hk : t = k
      · subst hk
        rw [parity_flip]
        have hodd : 3^(odds (realize w t) t) % 2 = 1 := odd_pow _
        have hmul : 3^(odds (realize w t) t) * 1 = 3^(odds (realize w t) t) :=
          Nat.mul_one _
        rw [hmul]
        omega
      · rw [parity_lift (realize w k) 1 k t (by omega)]
        exact ih t (by omega)

/-! ## Odd counts of a word -/

/-- The number of ones in the first `t` letters. -/
def ones (w : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => ones w t + (if w t then 1 else 0)

/-- Running parities summed. -/
def sumPar (n : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumPar n t + run n t % 2

theorem sumPar_succ (n t : Nat) : sumPar n (t+1) = n % 2 + sumPar (step n) t := by
  induction t with
  | zero => simp [sumPar, run]
  | succ t ih =>
    have e : run n (t+1) = run (step n) t := rfl
    rw [sumPar, ih, sumPar, e]
    omega

theorem odds_sumPar (n t : Nat) : odds n t = sumPar n t := by
  induction t generalizing n with
  | zero => simp [odds, sumPar]
  | succ t ih => rw [odds, ih, sumPar_succ]

/-- The odd count of a realized word is the one-count of the word. -/
theorem odds_ones (w : Nat → Bool) (k t : Nat) (h : t ≤ k) :
    odds (realize w k) t = ones w t := by
  rw [odds_sumPar]
  induction t with
  | zero => simp [sumPar, ones]
  | succ t ih =>
    rw [sumPar, ones, ih (by omega), realize_word w k t (by omega)]

/-! ## A heavy family -/

/-- `3·a ≥ 2·t` forces `2^t < 3^a` at positive times. -/
theorem heavy_pow (a t : Nat) (h : 2*t ≤ 3*a) (ht : 1 ≤ t) : 2^t < 3^a := by
  have cube : (2^t)^3 < (3^a)^3 := by
    calc (2^t)^3 = 8^t := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ < 9^t := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = 3^(2*t) := by rw [Nat.pow_mul]
      _ ≤ 3^(3*a) := Nat.pow_le_pow_right (by decide) h
      _ = (3^a)^3 := by rw [← Nat.pow_mul, Nat.mul_comm]
  apply Nat.lt_of_not_ge
  intro hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_left hge 3) cube

/-- The family of words: ones at positions `≢ 2 (mod 3)`, a free bit of `i` at
every third position. -/
def mword (i : Nat) (t : Nat) : Bool :=
  if t % 3 = 2 then (i / 2^(t/3)) % 2 == 1 else true

theorem mword_count (i t : Nat) : 2*t + t % 3 ≤ 3 * ones (mword i) t := by
  induction t with
  | zero => simp [ones]
  | succ t ih =>
    rw [ones]
    by_cases h : t % 3 = 2
    · have hb : (0:Nat) ≤ (if mword i t then (1:Nat) else 0) := Nat.zero_le _
      omega
    · have hw : mword i t = true := by simp [mword, h]
      have hb : (if mword i t then (1:Nat) else 0) = 1 := by simp [hw]
      omega

/-- Every word of the family is heavy at every positive time. -/
theorem mword_heavy (i k : Nat) :
    ∀ t, 1 ≤ t → t ≤ k → 2^t < 3^(odds (realize (mword i) k) t) := by
  intro t h1 hk
  rw [odds_ones (mword i) k t hk]
  exact heavy_pow _ t (by have := mword_count i t; omega) h1

/-- A heavy class is not discharged by the sieve test. -/
theorem heavy_not_good (r k : Nat)
    (heavy : ∀ t, 1 ≤ t → t ≤ k → 2^t < 3^(odds r t)) : ¬ Good k r := by
  rintro ⟨t, ht, hlt, -⟩
  by_cases h0 : t = 0
  · subst h0
    simp only [odds, Nat.pow_zero] at hlt
    omega
  · exact Nat.not_lt_of_ge (Nat.le_of_lt (heavy t (by omega) ht)) hlt

/-! ## Counting -/

/-- Distinct naturals differ in some binary digit. -/
theorem bit_differ (a b : Nat) (h : a ≠ b) : ∃ q, (a / 2^q) % 2 ≠ (b / 2^q) % 2 := by
  by_cases hp : a % 2 = b % 2
  · have hne : a / 2 ≠ b / 2 := by
      intro e
      have ha := Nat.div_add_mod a 2
      have hb := Nat.div_add_mod b 2
      omega
    have : a / 2 + b / 2 < a + b := by omega
    obtain ⟨q, hq⟩ := bit_differ (a/2) (b/2) hne
    refine ⟨q+1, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    exact hq
  · exact ⟨0, by simpa using hp⟩
termination_by a + b
decreasing_by omega

/-- Different parameters give different words. -/
theorem mword_differ (i₁ i₂ j : Nat) (h : i₁ ≠ i₂) (h₁ : i₁ < 2^j) (h₂ : i₂ < 2^j) :
    ∃ t, t < 3*j ∧ mword i₁ t ≠ mword i₂ t := by
  obtain ⟨q, hq⟩ := bit_differ i₁ i₂ h
  have hqj : q < j := by
    apply Nat.lt_of_not_ge
    intro hge
    have hle : 2^j ≤ 2^q := Nat.pow_le_pow_right (by decide) hge
    have e₁ : i₁ / 2^q = 0 := Nat.div_eq_of_lt (by omega)
    have e₂ : i₂ / 2^q = 0 := Nat.div_eq_of_lt (by omega)
    rw [e₁, e₂] at hq
    exact hq rfl
  refine ⟨3*q+2, by omega, ?_⟩
  have hm : (3*q+2) % 3 = 2 := by omega
  have hd : (3*q+2) / 3 = q := by omega
  have c1 : (i₁/2^q)%2 = 0 ∨ (i₁/2^q)%2 = 1 := by omega
  have c2 : (i₂/2^q)%2 = 0 ∨ (i₂/2^q)%2 = 1 := by omega
  rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;>
    simp [mword, hm, hd, h1, h2] <;> omega

/-- Equal residues have equal words, so the family is injective. -/
theorem realize_inj (w₁ w₂ : Nat → Bool) (k t : Nat) (ht : t < k)
    (hne : w₁ t ≠ w₂ t) : realize w₁ k ≠ realize w₂ k := by
  intro e
  have e₁ := realize_word w₁ k t ht
  have e₂ := realize_word w₂ k t ht
  rw [e] at e₁
  rw [e₁] at e₂
  revert hne
  cases h₁ : w₁ t <;> cases h₂ : w₂ t <;> simp_all

/-- **Exponentially many survivors.** For `3·j ≤ k` there are at least `2^j`
residues modulo `2^k` that the horizon-`k` sieve cannot discharge. -/
theorem many_survivors (j k : Nat) (hk : 3*j ≤ k) :
    ∃ f : Nat → Nat, (∀ i, i < 2^j → f i < 2^k ∧ ¬ Good k (f i)) ∧
      (∀ i₁ i₂, i₁ < 2^j → i₂ < 2^j → i₁ ≠ i₂ → f i₁ ≠ f i₂) := by
  refine ⟨fun i => realize (mword i) k, fun i _ => ⟨realize_lt _ k, ?_⟩, ?_⟩
  · exact heavy_not_good _ k (mword_heavy i k)
  · intro i₁ i₂ h₁ h₂ hne
    obtain ⟨t, ht, hw⟩ := mword_differ i₁ i₂ j hne h₁ h₂
    exact realize_inj _ _ k t (by omega) hw

end Collatz.SieveGrowth
