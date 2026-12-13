import Sieve.Fraction
import Collatz.Scale
import Collatz.Census

/-! The summation step of ASSESSMENT.md, "A converse, and the missing
inference": summing the per-prefix counts of `fraction` over all prefixes
and comparing with the capacity bound `Capacity.capacity` gives a single
inequality between the number of completions binom(t,a) and the
translation b. Only finite inequalities; the asymptotic reading
(log₂ b ≥ (H₂(log₃ 2) − o(1))·t) stays on paper. -/
namespace Collatz.SieveProof
open Family

/-- All bit words of length h. -/
def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | h+1 => (bitWords h).map (false :: ·) ++ (bitWords h).map (true :: ·)

theorem mem_bitWords {h : ℕ} {p : List Bool} (m : p ∈ bitWords h) : p.length = h := by
  induction h generalizing p with
  | zero => simp [bitWords] at m; simp [m]
  | succ h ih =>
    simp only [bitWords, List.mem_append, List.mem_map] at m
    rcases m with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> simp [ih hq]

theorem bitWords_nodup (h : ℕ) : (bitWords h).Nodup := by
  induction h with
  | zero => simp [bitWords]
  | succ h ih =>
    simp only [bitWords]
    rw [List.nodup_append]
    refine ⟨ih.map (fun _ _ e => by simpa using e), ih.map (fun _ _ e => by simpa using e), ?_⟩
    intro x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    simp at e

/-- Vandermonde over prefixes, as an inequality (natural subtraction only
enlarges the terms with count p > a). -/
theorem choose_le_sum (n : ℕ) : ∀ h a : ℕ,
    (n+h).choose a ≤ ((bitWords h).map fun p => n.choose (a - count p)).sum := by
  intro h
  induction h with
  | zero => intro a; simp [bitWords, count]
  | succ h ih =>
    intro a
    simp only [bitWords, List.map_append, List.map_map, List.sum_append]
    have e0 : ((bitWords h).map ((fun p => n.choose (a - count p)) ∘ (false :: ·))) =
        (bitWords h).map (fun p => n.choose (a - count p)) := by
      apply List.map_congr_left; intro p _; simp [count]
    have e1 : ((bitWords h).map ((fun p => n.choose (a - count p)) ∘ (true :: ·))) =
        (bitWords h).map (fun p => n.choose (a - 1 - count p)) := by
      apply List.map_congr_left; intro p _; simp only [Function.comp, count, Bool.toNat_true]; congr 1; omega
    rw [e0, e1]
    have i0 := ih a
    have i1 := ih (a-1)
    cases a with
    | zero =>
      simp only [Nat.choose_zero_right] at i0 i1 ⊢
      omega
    | succ a =>
      rw [show n+(h+1) = (n+h)+1 by omega, Nat.choose_succ_succ]
      simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at i0 i1 ⊢
      omega

private theorem sum_le {ps : List (List Bool)} (f g : List Bool → ℕ) (c : ℕ)
    (le : ∀ p ∈ ps, f p ≤ c * g p) : (ps.map f).sum ≤ c * (ps.map g).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (le p (by simp)) (ih fun q hq => le q (by simp [hq]))

/-- For every R and arbitrarily large t the factory parameters satisfy
3·binom(t,a) ≤ 2^loss · 5gt · (9L+4)·b·a·t. Since loss ≤ t/R and
a/t → log₃ 2 in the power window, this forces b to be exponential in t. -/
theorem tradeoff (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ R T : ℕ, ∃ t a b loss : ℕ,
      T ≤ t ∧ loss*R ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧ b%3 ≠ 0 ∧
      Combined.Scale L g t a b ∧
      3 * t.choose a ≤ 2^loss * (5*g*t) * ((9*L+4)*b*a*t) := by
  classical
  obtain ⟨g, pg, cg, f⟩ := fraction M L r pm cr
  refine ⟨g, pg, cg, fun R T => ?_⟩
  obtain ⟨t, a, b, loss, hT, hl, hL, hM, ho, h3, sc, each⟩ := f R T
  refine ⟨t, a, b, loss, hT, hl, hL, hM, ho, h3, sc, ?_⟩
  let h := t/8
  have pick : ∀ p : List Bool, ∃ X : List ℕ, p.length = h → (X.Nodup ∧ 0 < X.length ∧
      (t-h).choose (a-count p) ≤ 2^loss * (5*g*t*X.length) ∧
      ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧ trace b x (p++tail) x ∧
        (p++tail).length = t ∧ count (p++tail) = a ∧ ∀ k, L*b < runB b x k) := by
    intro p
    by_cases hp : p.length = h
    · obtain ⟨X, hX⟩ := each p hp
      exact ⟨X, fun _ => hX⟩
    · exact ⟨[], fun e => absurd e hp⟩
  choose X hX using pick
  let ps := bitWords h
  let Y := ps.flatMap X
  have spec : ∀ p ∈ ps, _ := fun p hp => hX p (mem_bitWords hp)
  -- distinct prefixes have disjoint start lists
  have nd : Y.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p hp => (spec p hp).1, ?_⟩
    apply (bitWords_nodup h).imp_of_mem
    intro p q hp hq ne
    rw [Function.onFun, List.disjoint_left]
    intro x xp xq
    obtain ⟨u, -, tu, lu, -⟩ := (spec p hp).2.2.2 x xp
    obtain ⟨v, -, tv, lv, -⟩ := (spec q hq).2.2.2 x xq
    have w := Combined.trace_word _ _ (by rw [lu, lv]) tu tv
    exact ne (List.append_inj_left w (by rw [mem_bitWords hp, mem_bitWords hq]))
  have all : ∀ x ∈ Y, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a := by
    intro x hx
    obtain ⟨p, hp, xp⟩ := List.mem_flatMap.mp hx
    obtain ⟨u, -, tu, lu, cu, big⟩ := (spec p hp).2.2.2 x xp
    have := big 0
    simp only [runB] at this
    exact ⟨by omega, p++u, tu, lu, cu⟩
  -- the power gap D = g·b
  have eq : 2^t = 3^a + g*b := sc.gap
  have pb : 0 < b := by omega
  have pD : 0 < g*b := Nat.mul_pos pg pb
  have cap := Capacity.capacity ho eq pD Y nd all
  have rel : 2^t ≤ (9*L+4)*(g*b) := by
    have := sc.left
    rw [eq] at this ⊢
    nlinarith
  -- capacity in cleared form: 3·|Y|·D ≤ b·a·t·2^t
  have bud : 3*Y.length*(g*b) ≤ b*a*t*2^t := by
    have m := Nat.mul_le_mul_right (3*(g*b)) cap
    have d := Nat.div_mul_le_self (b*a*2^t) (3*(g*b))
    calc 3*Y.length*(g*b) = Y.length*(3*(g*b)) := by ring
      _ ≤ b*a*2^t/(3*(g*b))*t*(3*(g*b)) := m
      _ = b*a*2^t/(3*(g*b))*(3*(g*b))*t := by ring
      _ ≤ b*a*2^t*t := Nat.mul_le_mul_right t d
      _ = b*a*t*2^t := by ring
  have cnt : 3*Y.length ≤ (9*L+4)*b*a*t := by
    apply Nat.le_of_mul_le_mul_right _ pD
    calc 3*Y.length*(g*b) ≤ b*a*t*2^t := bud
      _ ≤ b*a*t*((9*L+4)*(g*b)) := Nat.mul_le_mul_left _ rel
      _ = (9*L+4)*b*a*t*(g*b) := by ring
  -- Vandermonde and the per-prefix bounds
  have ht : t-h+h = t := Nat.sub_add_cancel (Nat.div_le_self t 8)
  have vd := choose_le_sum (t-h) h a
  rw [ht] at vd
  have sm := sum_le (ps := ps) (fun p => (t-h).choose (a-count p))
    (fun p => (X p).length) (2^loss*(5*g*t))
    (fun p hp => by rw [← Nat.mul_assoc] at *; simpa [Nat.mul_assoc] using (spec p hp).2.2.1)
  have len : Y.length = (ps.map fun p => (X p).length).sum := by
    simp [Y, List.length_flatMap]
  rw [← len] at sm
  calc 3 * t.choose a ≤ 3 * (2^loss*(5*g*t) * Y.length) :=
        Nat.mul_le_mul_left 3 (vd.trans sm)
    _ = 2^loss*(5*g*t) * (3*Y.length) := by ring
    _ ≤ 2^loss*(5*g*t) * ((9*L+4)*b*a*t) := Nat.mul_le_mul_left _ cnt

/-- (t/a)^a ≤ binom(t,a), cleared of denominators. -/
theorem pow_le_choose' : ∀ a t : ℕ, a ≤ t → t^a ≤ a^a * t.choose a := by
  intro a
  induction a with
  | zero => intro t _; simp
  | succ a ih =>
    intro t l
    obtain ⟨t, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
    have i := ih t (by omega)
    have key : ((t+1)*a)^a ≤ ((a+1)*t)^a := Nat.pow_le_pow_left (by nlinarith) a
    rw [Nat.mul_pow, Nat.mul_pow] at key
    have pas : (a+1)*(t+1).choose (a+1) = (t+1)*t.choose a := by
      rw [Nat.add_one_mul_choose_eq t a]; ring
    have pa : 0 < a^a := Nat.pow_self_pos
    have half : (t+1)^a ≤ (a+1)^a * t.choose a := by
      apply Nat.le_of_mul_le_mul_right _ pa
      calc (t+1)^a * a^a ≤ (a+1)^a * t^a := by linarith [key]
        _ ≤ (a+1)^a * (a^a * t.choose a) := Nat.mul_le_mul_left _ i
        _ = (a+1)^a * t.choose a * a^a := by ring
    calc (t+1)^(a+1) = (t+1)^a * (t+1) := by ring
      _ ≤ (a+1)^a * t.choose a * (t+1) := Nat.mul_le_mul_right _ half
      _ = (a+1)^a * ((a+1)*(t+1).choose (a+1)) := by rw [pas]; ring
      _ = (a+1)^(a+1) * (t+1).choose (a+1) := by ring

/-- In the factory's power window 4a ≤ 3t, binom(t,a) ≥ (4/3)^a. -/
theorem four_thirds {t a : ℕ} (h : 4*a ≤ 3*t) : 4^a ≤ 3^a * t.choose a := by
  have pa : 0 < a^a := Nat.pow_self_pos
  apply Nat.le_of_mul_le_mul_right _ pa
  calc 4^a * a^a = (4*a)^a := by rw [Nat.mul_pow]
    _ ≤ (3*t)^a := Nat.pow_le_pow_left h a
    _ = 3^a * t^a := by rw [Nat.mul_pow]
    _ ≤ 3^a * (a^a * t.choose a) := Nat.mul_le_mul_left _ (pow_le_choose' a t (by omega))
    _ = 3^a * t.choose a * a^a := by ring

/-- The factory's translation is exponential in t: with t ≤ 2a,
(4/3)^(t/2) ≤ (4/3)^a ≤ 2^loss · 5gt · (9L+4)·b·a·t / 3 and loss ≤ t/R. -/
theorem exponential (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ R T : ℕ, ∃ t a b loss : ℕ,
      T ≤ t ∧ loss*R ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧ b%3 ≠ 0 ∧
      Combined.Scale L g t a b ∧
      3 * 4^a ≤ 3^a * (2^loss * (5*g*t) * ((9*L+4)*b*a*t)) := by
  obtain ⟨g, pg, cg, f⟩ := tradeoff M L r pm cr
  refine ⟨g, pg, cg, fun R T => ?_⟩
  obtain ⟨t, a, b, loss, hT, hl, hL, hM, ho, h3, sc, bd⟩ := f R T
  refine ⟨t, a, b, loss, hT, hl, hL, hM, ho, h3, sc, ?_⟩
  calc 3 * 4^a ≤ 3 * (3^a * t.choose a) := Nat.mul_le_mul_left 3 (four_thirds sc.high)
    _ = 3^a * (3 * t.choose a) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bd

end Collatz.SieveProof
