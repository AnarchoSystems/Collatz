import Collatz.polymaps.OnePrime

/-!
# Superlinear expansion does not prevent universality

Question Q1 of `Collatz/polymaps/COMPUTABILITY.md`: can a residue-polynomial
map be universal if every *expanding* branch has degree ≥ 2? Conway's
encoding multiplies by fixed rationals, i.e. uses linear expansion. Here
every expanding branch is quadratic, and the remaining branches are
`x ↦ x/2`, `x ↦ x/3` and the identity. The construction answers Q1:
yes.

Encoding of a two-counter (Minsky) machine with states `q < Q`:

    enc (q, a, b) = 6q + 1 + 6Q · 2^a 3^b,

which is coprime to 6. On such `x`, with `k = 2^a 3^b = x / 6Q`, the
quadratic branch sends `x` to `k · (α k + 6q' + 1) = 2^a 3^b · enc(next)`,
and the contraction branches strip exactly the cofactor `2^a 3^b` (the new
encoding is coprime to 6). The instruction `q = (x mod 6Q)/6` and the zero
tests `k mod 2`, `k mod 3` are functions of `x mod 36Q`, and on each residue
class `k` is affine in the class index (`k_affine`). So `T` is a residue map
modulo `36Q` whose branches are polynomials of degree ≤ 2 (`T_def`).

Main results (no external hypotheses):

* `simulate`: the orbit of `enc c` passes through `enc (run n c)` for all `n`;
* `halts_iff_fixed`: the machine reaches a `halt` instruction iff the orbit
  of `enc c` reaches a fixed point of `T`;
* `per_iff`: the orbit of `enc c` is eventually periodic iff the run from
  `c` is eventually periodic (halts or loops).

Since two-counter machines are universal (Minsky 1967), reachability of
the fixed-point set is Σ₁-complete for a suitable fixed `T` of this form.
-/

namespace Collatz.Polymaps.Universal

/-- Instructions of a two-counter machine. Counter `false` is `a` (prime 2),
counter `true` is `b` (prime 3). `dec c nz z` decrements a nonzero counter
and jumps to `nz`, or jumps to `z` if the counter is zero. -/
inductive Instr
  | inc (c : Bool) (q : Nat)
  | dec (c : Bool) (nz z : Nat)
  | halt

/-- Configurations `(q, a, b)`. -/
abbrev Config := Nat × Nat × Nat

def step (prog : Nat → Instr) (c : Config) : Config :=
  match prog c.1 with
  | .inc false q' => (q', c.2.1 + 1, c.2.2)
  | .inc true q' => (q', c.2.1, c.2.2 + 1)
  | .dec false nz z => if c.2.1 = 0 then (z, 0, c.2.2) else (nz, c.2.1 - 1, c.2.2)
  | .dec true nz z => if c.2.2 = 0 then (z, c.2.1, 0) else (nz, c.2.1, c.2.2 - 1)
  | .halt => c

def run (prog : Nat → Instr) (c : Config) : Nat → Config
  | 0 => c
  | n+1 => step prog (run prog c n)

/-- All jump targets of states below `Q` are below `Q`, and no zero test
jumps to itself (such a jump is a trivial infinite loop). -/
def WF (prog : Nat → Instr) (Q : Nat) : Prop :=
  ∀ q, q < Q → match prog q with
    | .inc _ q' => q' < Q
    | .dec _ nz z => nz < Q ∧ z < Q ∧ z ≠ q
    | .halt => True

def enc (Q : Nat) (c : Config) : Nat := 6 * c.1 + 1 + 6 * Q * (2^c.2.1 * 3^c.2.2)

/-- The residue map. -/
def T (prog : Nat → Instr) (Q x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else if x % 3 = 0 then x / 3 else
  if x % 6 ≠ 1 ∨ Q = 0 then x else
  let q := x % (6 * Q) / 6
  let k := x / (6 * Q)
  match prog q with
  | .halt => x
  | .inc false q' => k * (12 * Q * k + (6 * q' + 1))
  | .inc true q' => k * (18 * Q * k + (6 * q' + 1))
  | .dec false nz z => if k % 2 = 0 then k * (3 * Q * k + (6 * nz + 1)) else k * (6 * Q * k + (6 * z + 1))
  | .dec true nz z => if k % 3 = 0 then k * (2 * Q * k + (6 * nz + 1)) else k * (6 * Q * k + (6 * z + 1))

/-- Restating the definition: one branch per case. -/
theorem T_def (prog : Nat → Instr) (Q x : Nat) : T prog Q x =
    if x % 2 = 0 then x / 2 else if x % 3 = 0 then x / 3 else
    if x % 6 ≠ 1 ∨ Q = 0 then x else
    match prog (x % (6 * Q) / 6) with
    | .halt => x
    | .inc false q' => x / (6*Q) * (12 * Q * (x / (6*Q)) + (6 * q' + 1))
    | .inc true q' => x / (6*Q) * (18 * Q * (x / (6*Q)) + (6 * q' + 1))
    | .dec false nz z => if x / (6*Q) % 2 = 0 then x / (6*Q) * (3 * Q * (x / (6*Q)) + (6 * nz + 1))
        else x / (6*Q) * (6 * Q * (x / (6*Q)) + (6 * z + 1))
    | .dec true nz z => if x / (6*Q) % 3 = 0 then x / (6*Q) * (2 * Q * (x / (6*Q)) + (6 * nz + 1))
        else x / (6*Q) * (6 * Q * (x / (6*Q)) + (6 * z + 1)) := rfl

/-- On each residue class modulo `36Q`, `k = x / 6Q` is affine in the class
index and all branch data (`x mod 2`, `x mod 3`, `x mod 6`, the state
`x mod 6Q / 6`, `k mod 2`, `k mod 3`) depend only on the class. -/
theorem k_affine (Q x : Nat) (hQ : 0 < Q) :
    x / (6 * Q) = x % (36 * Q) / (6 * Q) + 6 * (x / (36 * Q)) := by
  conv => lhs; rw [← Nat.mod_add_div x (36 * Q)]
  rw [show 36 * Q * (x / (36 * Q)) = 6 * Q * (6 * (x / (36 * Q))) by
    grind]
  exact Nat.add_mul_div_left _ _ (by omega)

theorem class_data (Q x : Nat) (hQ : 0 < Q) :
    x % (6 * Q) = x % (36 * Q) % (6 * Q) ∧
    x / (6 * Q) % 6 = x % (36 * Q) / (6 * Q) % 6 ∧
    x % 6 = x % (36 * Q) % 6 := by
  have d1 : 6 * Q ∣ 36 * Q := ⟨6, by grind⟩
  have d2 : 6 ∣ 36 * Q := ⟨6 * Q, by grind⟩
  refine ⟨(Nat.mod_mod_of_dvd x d1).symm, ?_, (Nat.mod_mod_of_dvd x d2).symm⟩
  rw [k_affine Q x hQ, Nat.add_mul_mod_self_left]

/-! ## Arithmetic of the encoding -/

def iter (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (iter f x n)

theorem iter_add (f : Nat → Nat) (x n m : Nat) : iter f x (n + m) = iter f (iter f x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, iter, ih, iter]

theorem two_pow_mod3 (a : Nat) : 2^a % 3 = 1 ∨ 2^a % 3 = 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> simp

theorem pp_pos (a b : Nat) : 0 < 2^a * 3^b := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by decide))

theorem enc_mod6 (Q : Nat) (c : Config) : enc Q c % 6 = 1 := by
  unfold enc; grind

theorem enc_mod2 (Q : Nat) (c : Config) : enc Q c % 2 = 1 := by
  have := enc_mod6 Q c; omega

theorem enc_mod3 (Q : Nat) (c : Config) : enc Q c % 3 = 1 := by
  have := enc_mod6 Q c; omega

theorem enc_modQ {Q : Nat} {c : Config} (hq : c.1 < Q) : enc Q c % (6 * Q) / 6 = c.1 := by
  unfold enc
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

theorem enc_divQ {Q : Nat} {c : Config} (hq : c.1 < Q) : enc Q c / (6 * Q) = 2^c.2.1 * 3^c.2.2 := by
  unfold enc
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem T_two (prog : Nat → Instr) (Q y : Nat) : T prog Q (2 * y) = y := by
  rw [T, ite_eq_left (Nat.mul_mod_right 2 y), Nat.mul_div_cancel_left _ (by decide)]

theorem T_three (prog : Nat → Instr) (Q y : Nat) (hy : y % 2 = 1) : T prog Q (3 * y) = y := by
  have odd : 3 * y % 2 = 1 := by rw [Nat.mul_mod, hy]
  rw [T, ite_eq_right (by omega), ite_eq_left (Nat.mul_mod_right 3 y), Nat.mul_div_cancel_left _ (by decide)]

/-- Stripping the cofactor: `a + b` contraction steps. -/
theorem strip (prog : Nat → Instr) (Q : Nat) {L : Nat} (h2 : L % 2 = 1)
    (a b : Nat) : iter (T prog Q) (2^a * 3^b * L) (a + b) = L := by
  induction a with
  | zero =>
    rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul]
    induction b with
    | zero => simp [iter]
    | succ b ih =>
      rw [show b + 1 = 1 + b by omega, iter_add]
      have odd : 3^b * L % 2 = 1 := by rw [Nat.mul_mod, Nat.pow_mod]; simp [h2]
      have : iter (T prog Q) (3^(1+b) * L) 1 = 3^b * L := by
        show T prog Q (3^(1+b) * L) = _
        rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, T_three prog Q _ odd]
      rw [this, ih]
  | succ a ih =>
    rw [show a + 1 + b = 1 + (a + b) by omega, iter_add]
    have : iter (T prog Q) (2^(a+1) * 3^b * L) 1 = 2^a * 3^b * L := by
      show T prog Q (2^(a+1) * 3^b * L) = _
      rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, Nat.mul_assoc, T_two, Nat.mul_assoc]
    rw [this, ih]

/-! ## One machine step -/

def Valid (Q : Nat) (c : Config) : Prop := c.1 < Q

theorem step_valid {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) : Valid Q (step prog c) := by
  have w := wf c.1 hc
  unfold step Valid
  cases hp : prog c.1 with
  | inc b q' => rw [hp] at w; cases b <;> simpa using w
  | dec b nz z =>
    rw [hp] at w
    cases b
    · by_cases h : c.2.1 = 0 <;> simp [h, w.1, w.2.1]
    · by_cases h : c.2.2 = 0 <;> simp [h, w.1, w.2.1]
  | halt => exact hc

theorem run_valid {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) (n : Nat) : Valid Q (run prog c n) := by
  induction n with
  | zero => exact hc
  | succ n ih => exact step_valid wf ih

/-- `T` on an encoding: the cofactor `2^i 3^j` times the next encoding, and
cofactor `1` on a halt instruction. -/
theorem T_enc {prog : Nat → Instr} {Q : Nat} {c : Config} (hc : Valid Q c) :
    ∃ i j, T prog Q (enc Q c) = 2^i * 3^j * enc Q (step prog c) ∧
      (prog c.1 = .halt → i = 0 ∧ j = 0) := by
  obtain ⟨q, a, b⟩ := c
  unfold Valid at hc
  simp only at hc
  have hQ : 0 < Q := by omega
  have m2 := enc_mod2 Q (q, a, b)
  have m3 := enc_mod3 Q (q, a, b)
  have m6 := enc_mod6 Q (q, a, b)
  have hq : enc Q (q, a, b) % (6 * Q) / 6 = q := enc_modQ (c := (q, a, b)) hc
  have hk : enc Q (q, a, b) / (6 * Q) = 2^a * 3^b := enc_divQ (c := (q, a, b)) hc
  have hT : T prog Q (enc Q (q, a, b)) = match prog q with
    | .halt => enc Q (q, a, b)
    | .inc false q' => 2^a * 3^b * (12 * Q * (2^a * 3^b) + (6 * q' + 1))
    | .inc true q' => 2^a * 3^b * (18 * Q * (2^a * 3^b) + (6 * q' + 1))
    | .dec false nz z => if 2^a * 3^b % 2 = 0 then 2^a * 3^b * (3 * Q * (2^a * 3^b) + (6 * nz + 1))
        else 2^a * 3^b * (6 * Q * (2^a * 3^b) + (6 * z + 1))
    | .dec true nz z => if 2^a * 3^b % 3 = 0 then 2^a * 3^b * (2 * Q * (2^a * 3^b) + (6 * nz + 1))
        else 2^a * 3^b * (6 * Q * (2^a * 3^b) + (6 * z + 1)) := by
    rw [T_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hq, hk]
  rw [hT]
  unfold step
  simp only
  cases hp : prog q with
  | halt => exact ⟨0, 0, by simp, fun _ => ⟨rfl, rfl⟩⟩
  | inc cb q' =>
    refine ⟨a, b, ?_, fun h => by simp at h⟩
    cases cb <;> (simp only; unfold enc; simp only; grind)
  | dec cb nz z =>
    refine ⟨a, b, ?_, fun h => by simp at h⟩
    cases cb
    · simp only
      by_cases ha : a = 0
      · subst ha
        have : 2^0 * 3^b % 2 ≠ 0 := by rw [Nat.pow_zero, Nat.one_mul, Nat.pow_mod]; simp
        rw [ite_eq_right this, ite_eq_left rfl]
        unfold enc; simp only; grind
      · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        have : 2^(a'+1) * 3^b % 2 = 0 := by
          rw [Nat.pow_succ, Nat.mul_comm (2^a') 2, Nat.mul_assoc, Nat.mul_mod_right]
        rw [ite_eq_left this, ite_eq_right (by omega)]
        unfold enc; simp only [Nat.add_sub_cancel]; grind
    · simp only
      by_cases hb : b = 0
      · subst hb
        have : 2^a * 3^0 % 3 ≠ 0 := by
          rw [Nat.pow_zero, Nat.mul_one]; have := two_pow_mod3 a; omega
        rw [ite_eq_right this, ite_eq_left rfl]
        unfold enc; simp only; grind
      · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have : 2^a * 3^(b'+1) % 3 = 0 := by
          rw [Nat.pow_succ, Nat.mul_comm (3^b') 3, Nat.mul_left_comm, Nat.mul_mod_right]
        rw [ite_eq_left this, ite_eq_right (by omega)]
        unfold enc; simp only [Nat.add_sub_cancel]; grind

/-- **Simulation.** -/
theorem simulate {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) (n : Nat) : ∃ t, iter (T prog Q) (enc Q c) t = enc Q (run prog c n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨i, j, hT, _⟩ := T_enc (prog := prog) (run_valid wf hc n)
    refine ⟨t + 1 + (i + j), ?_⟩
    rw [iter_add _ _ (t + 1),
      show iter (T prog Q) (enc Q c) (t + 1) = T prog Q (iter (T prog Q) (enc Q c) t) from rfl,
      ht, hT, strip prog Q (enc_mod2 Q _)]
    rfl

/-! ## Fixed points -/

theorem pp_inj {a b c d : Nat} (e : 2^a * 3^b = 2^c * 3^d) : a = c ∧ b = d := by
  have h3 : ∀ {b d : Nat}, 3^b = 3^d → b = d := by
    intro b d h
    rcases Nat.lt_trichotomy b d with l | e | g
    · have := Nat.pow_lt_pow_right (by decide : 1 < 3) l; omega
    · exact e
    · have := Nat.pow_lt_pow_right (by decide : 1 < 3) g; omega
  induction a generalizing c with
  | zero =>
    cases c with
    | zero => simp at e; exact ⟨rfl, h3 e⟩
    | succ c =>
      exfalso
      have : (2^0 * 3^b) % 2 = 0 := by
        rw [e, Nat.pow_succ, Nat.mul_comm (2^c) 2, Nat.mul_assoc, Nat.mul_mod_right]
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_mod] at this; simp at this
  | succ a ih =>
    cases c with
    | zero =>
      exfalso
      have : (2^0 * 3^d) % 2 = 0 := by
        rw [← e, Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, Nat.mul_mod_right]
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_mod] at this; simp at this
    | succ c =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_comm (2^c) 2,
        Nat.mul_assoc, Nat.mul_assoc] at e
      have := ih (Nat.eq_of_mul_eq_mul_left (by decide) e)
      exact ⟨by rw [this.1], this.2⟩

theorem enc_inj {Q : Nat} {c d : Config} (hc : Valid Q c) (hd : Valid Q d)
    (e : enc Q c = enc Q d) : c = d := by
  have q := enc_modQ (Q := Q) hc
  have k := enc_divQ (Q := Q) hc
  rw [e, enc_modQ hd] at q
  rw [e, enc_divQ hd] at k
  obtain ⟨ha, hb⟩ := pp_inj k
  obtain ⟨_, _, _⟩ := c; obtain ⟨_, _, _⟩ := d
  simp_all

/-- Every orbit value is a `2,3`-cofactor times the encoding of a reached
configuration. -/
theorem orbit_form {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) (t : Nat) :
    ∃ n i j, iter (T prog Q) (enc Q c) t = 2^i * 3^j * enc Q (run prog c n) := by
  induction t with
  | zero => exact ⟨0, 0, 0, by simp [iter, run]⟩
  | succ t ih =>
    obtain ⟨n, i, j, h⟩ := ih
    show ∃ n i j, T prog Q (iter (T prog Q) (enc Q c) t) = _
    rw [h]
    have L2 := enc_mod2 Q (run prog c n)
    have L3 := enc_mod3 Q (run prog c n)
    cases i with
    | succ i =>
      refine ⟨n, i, j, ?_⟩
      have e : 2^(i+1) * 3^j * enc Q (run prog c n) = 2 * (2^i * 3^j * enc Q (run prog c n)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      rw [T, ite_eq_left (by rw [e, Nat.mul_mod_right]), e, Nat.mul_div_cancel_left _ (by decide)]
    | zero =>
      cases j with
      | succ j =>
        refine ⟨n, 0, j, ?_⟩
        have e : 2^0 * 3^(j+1) * enc Q (run prog c n) = 3 * (2^0 * 3^j * enc Q (run prog c n)) := by
          rw [Nat.pow_succ, Nat.mul_comm (3^j) 3]; grind
        have odd : 2^0 * 3^(j+1) * enc Q (run prog c n) % 2 = 1 := by
          rw [Nat.pow_zero, Nat.one_mul, Nat.mul_mod, Nat.pow_mod, L2]; simp
        rw [T, ite_eq_right (by omega), ite_eq_left (by rw [e, Nat.mul_mod_right]), e,
          Nat.mul_div_cancel_left _ (by decide)]
      | zero =>
        obtain ⟨i', j', hT, _⟩ := T_enc (prog := prog) (run_valid wf hc n)
        exact ⟨n + 1, i', j', by simp only [Nat.pow_zero, Nat.one_mul]; exact hT⟩

theorem step_fixed {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) (h : step prog c = c) : prog c.1 = .halt := by
  have w := wf c.1 hc
  obtain ⟨q, a, b⟩ := c
  simp only at w ⊢
  unfold step at h
  simp only at h
  cases hp : prog q with
  | halt => rfl
  | inc cb q' => rw [hp] at h; cases cb <;> simp at h
  | dec cb nz z =>
    rw [hp] at h w
    cases cb
    · by_cases ha : a = 0
      · simp [ha] at h; exact absurd h w.2.2
      · simp [ha] at h; omega
    · by_cases hb : b = 0
      · simp [hb] at h; exact absurd h w.2.2
      · simp [hb] at h; omega

/-- **The machine halts iff the orbit reaches a fixed point of `T`.** -/
theorem halts_iff_fixed {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) :
    (∃ n, prog (run prog c n).1 = .halt) ↔
    ∃ t, T prog Q (iter (T prog Q) (enc Q c) t) = iter (T prog Q) (enc Q c) t := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨t, ht⟩ := simulate wf hc n
    refine ⟨t, ?_⟩
    rw [ht]
    obtain ⟨i, j, hT, h0⟩ := T_enc (prog := prog) (run_valid wf hc n)
    obtain ⟨rfl, rfl⟩ := h0 hn
    have st : step prog (run prog c n) = run prog c n := by
      unfold step; rw [hn]
    rw [hT, st]; simp
  · rintro ⟨t, ht⟩
    obtain ⟨n, i, j, h⟩ := orbit_form wf hc t
    rw [h] at ht
    have L2 := enc_mod2 Q (run prog c n)
    have L3 := enc_mod3 Q (run prog c n)
    have pos : 0 < enc Q (run prog c n) := by omega
    cases i with
    | succ i =>
      exfalso
      have e : 2^(i+1) * 3^j * enc Q (run prog c n) = 2 * (2^i * 3^j * enc Q (run prog c n)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2^i) 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
      rw [T, ite_eq_left (by rw [e, Nat.mul_mod_right]), e, Nat.mul_div_cancel_left _ (by decide)] at ht
      have : 0 < 2^i * 3^j * enc Q (run prog c n) := Nat.mul_pos (pp_pos i j) pos
      omega
    | zero =>
      cases j with
      | succ j =>
        exfalso
        have e : 2^0 * 3^(j+1) * enc Q (run prog c n) = 3 * (2^0 * 3^j * enc Q (run prog c n)) := by
          rw [Nat.pow_succ, Nat.mul_comm (3^j) 3]; grind
        have odd : 2^0 * 3^(j+1) * enc Q (run prog c n) % 2 = 1 := by
          rw [Nat.pow_zero, Nat.one_mul, Nat.mul_mod, Nat.pow_mod, L2]; simp
        rw [T, ite_eq_right (by omega), ite_eq_left (by rw [e, Nat.mul_mod_right]), e,
          Nat.mul_div_cancel_left _ (by decide)] at ht
        have : 0 < 2^0 * 3^j * enc Q (run prog c n) := Nat.mul_pos (pp_pos 0 j) pos
        omega
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul] at ht
        obtain ⟨i', j', hT, _⟩ := T_enc (prog := prog) (run_valid wf hc n)
        rw [hT] at ht
        have v := run_valid wf hc n
        have v' := step_valid wf v
        have s2 := enc_mod2 Q (step prog (run prog c n))
        have s3 := enc_mod3 Q (step prog (run prog c n))
        cases i' with
        | succ i' =>
          exfalso
          have : 2^(i'+1) * 3^j' * enc Q (step prog (run prog c n)) % 2 = 0 := by
            rw [Nat.pow_succ, Nat.mul_comm (2^i') 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_mod_right]
          omega
        | zero =>
          cases j' with
          | succ j' =>
            exfalso
            have : 2^0 * 3^(j'+1) * enc Q (step prog (run prog c n)) % 3 = 0 := by
              rw [Nat.pow_succ, Nat.mul_comm (3^j') 3]; grind
            omega
          | zero =>
            simp only [Nat.pow_zero, Nat.one_mul] at ht
            exact ⟨n, step_fixed wf v (enc_inj v' v ht)⟩

/-! ## A concrete instance (non-vacuity of the hypotheses) -/

/-- Move counter `a` into counter `b`, then halt. -/
def transfer : Nat → Instr
  | 0 => .dec false 1 2
  | 1 => .inc true 0
  | _ => .halt

theorem transfer_wf : WF transfer 3 := by
  intro q hq
  rcases q with _ | _ | _ | q <;> simp [transfer] <;> omega

/-- From `(0, 3, 0)` the machine halts, so the orbit of `enc 3 (0,3,0) = 145`
under the quadratic-expansion map reaches a fixed point (it is `499`). -/
theorem transfer_fixed :
    ∃ t, T transfer 3 (iter (T transfer 3) (enc 3 (0, 3, 0)) t) = iter (T transfer 3) (enc 3 (0, 3, 0)) t :=
  (halts_iff_fixed transfer_wf (c := (0, 3, 0)) (show 0 < 3 by decide)).1 ⟨7, rfl⟩

/-! ## Eventual periodicity (the PER version)

The orbit of `enc c` is eventually periodic iff the machine's run from `c`
is eventually periodic (it halts or loops). No third prime is needed:
non-periodic runs visit infinitely many configurations, and `enc` is
injective. Eventual periodicity of two-counter runs is undecidable
(standard: simulate a Turing machine that also writes a step count, so
non-halting runs are unbounded), hence PER for a suitable fixed map of
this form is Σ₁-complete. -/

/-- Eventual periodicity of an orbit. -/
def EvPer (f : Nat → Nat) (x : Nat) : Prop := ∃ t P, 0 < P ∧ iter f x (t + P) = iter f x t

/-- Eventual periodicity of a run. -/
def RunPer (prog : Nat → Instr) (c : Config) : Prop :=
  ∃ n P, 0 < P ∧ run prog c (n + P) = run prog c n

theorem run_add (prog : Nat → Instr) (c : Config) (n m : Nat) :
    run prog c (n + m) = run prog (run prog c n) m := by
  induction m with
  | zero => rfl
  | succ m ih => show step prog (run prog c (n + m)) = step prog (run prog (run prog c n) m); rw [ih]

/-- `simulate` with at least one map step per machine step. -/
theorem simulate_ge {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) (n : Nat) :
    ∃ t, n ≤ t ∧ iter (T prog Q) (enc Q c) t = enc Q (run prog c n) := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    obtain ⟨t, hn, ht⟩ := ih
    obtain ⟨i, j, hT, _⟩ := T_enc (prog := prog) (run_valid wf hc n)
    refine ⟨t + 1 + (i + j), by omega, ?_⟩
    rw [iter_add _ _ (t + 1),
      show iter (T prog Q) (enc Q c) (t + 1) = T prog Q (iter (T prog Q) (enc Q c) t) from rfl,
      ht, hT, strip prog Q (enc_mod2 Q _)]
    rfl

/-- On an eventually periodic orbit every value occurs before time `t + P`. -/
theorem ev_small (f : Nat → Nat) (x t P : Nat) (hP : 0 < P)
    (h : iter f x (t + P) = iter f x t) : ∀ u, ∃ v, v < t + P ∧ iter f x u = iter f x v := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    by_cases hu : u < t + P
    · exact ⟨u, hu, rfl⟩
    · obtain ⟨v, hv, e⟩ := ih (u - P) (by omega)
      refine ⟨v, hv, ?_⟩
      have : u = (t + P) + (u - P - t) := by omega
      rw [this, iter_add, h, ← iter_add, ← e]
      congr 1; omega

/-- **PER version.** The orbit of `enc c` is eventually periodic iff the
run of the machine from `c` is eventually periodic. -/
theorem per_iff {prog : Nat → Instr} {Q : Nat} (wf : WF prog Q) {c : Config}
    (hc : Valid Q c) : EvPer (T prog Q) (enc Q c) ↔ RunPer prog c := by
  constructor
  · rintro ⟨t, P, hP, h⟩
    have hv : ∀ n, ∃ v, v < t + P ∧ iter (T prog Q) (enc Q c) v = enc Q (run prog c n) := by
      intro n
      obtain ⟨τ, _, hτ⟩ := simulate_ge wf hc n
      obtain ⟨v, hv, e⟩ := ev_small _ _ t P hP h τ
      exact ⟨v, hv, e ▸ hτ⟩
    let g : Nat → Nat := fun n => Classical.choose (hv n)
    have hg : ∀ n, n ≤ t + P → g n < t + P := fun n _ => (Classical.choose_spec (hv n)).1
    obtain ⟨i, j, hij, _, he⟩ := OnePrime.pigeon (t + P) g hg
    have ei := (Classical.choose_spec (hv i)).2
    have ej := (Classical.choose_spec (hv j)).2
    have : run prog c i = run prog c j :=
      enc_inj (run_valid wf hc i) (run_valid wf hc j) (by
        show enc Q (run prog c i) = enc Q (run prog c j)
        rw [← ei, ← ej]; exact congrArg _ he)
    exact ⟨i, j - i, by omega, by rw [show i + (j - i) = j by omega]; exact this.symm⟩
  · rintro ⟨n, P, hP, h⟩
    obtain ⟨t, _, ht⟩ := simulate_ge wf hc n
    obtain ⟨s, hs, es⟩ := simulate_ge wf (run_valid wf hc n) P
    refine ⟨t, s, by omega, ?_⟩
    rw [iter_add, ht, es, ← run_add, h]

/-- Non-vacuity: a halt-free machine whose run loops with period 2,
`(0,0,0) → (1,1,0) → (0,0,0)`. -/
def bounce : Nat → Instr
  | 0 => .inc false 1
  | 1 => .dec false 0 0
  | _ => .halt

theorem bounce_wf : WF bounce 2 := by
  intro q hq
  rcases q with _ | _ | q <;> simp [bounce] <;> omega

/-- The machine `bounce` never halts but loops, so the orbit of
`enc 2 (0,0,0)` is eventually periodic without reaching a fixed point. -/
theorem bounce_per : EvPer (T bounce 2) (enc 2 (0, 0, 0)) :=
  (per_iff bounce_wf (c := (0, 0, 0)) (show 0 < 2 by decide)).2 ⟨0, 2, by decide, rfl⟩

end Collatz.Polymaps.Universal
