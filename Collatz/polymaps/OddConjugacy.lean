/-
# Exact odd-state conjugacy for binary affine tables

The encoding `n ↦ 2*n+1` transports an affine table with one division
by two into the odd states of a second residue table. The transformed
table reads one additional binary digit. Its signed numerator has
exactly one factor of two on every encoded input.
-/

namespace Collatz.Polymaps.OddConjugacy

def BinaryTable (k : Nat) (f : Nat → Nat) (a b : Nat → Int) :=
  1 ≤ k ∧ (∀ r, 0 < a r) ∧ (∀ r, a r % 2 = 1) ∧
    ∀ n : Nat, 2 * (f n : Int) = a (n % 2 ^ k) * (n : Int) + b (n % 2 ^ k)

def encode (n : Nat) : Nat := 2 * n + 1

def lookup (k x : Nat) : Nat := (x % 2 ^ (k + 1)) / 2

def translation (a b : Nat → Int) (r : Nat) : Int := 2 * b r + 2 - a r

def numerator (k : Nat) (a b : Nat → Int) (x : Nat) : Int :=
  a (lookup k x) * x + translation a b (lookup k x)

def g (k : Nat) (a b : Nat → Int) (x : Nat) : Nat :=
  ite (x % 2 = 0) (x / 2) (numerator k a b x / 2).toNat

theorem encode_eq_iff {n m : Nat} : Iff (encode n = encode m) (n = m) := by
  unfold encode
  omega

theorem lookup_encode (k n : Nat) : lookup k (encode n) = n % 2 ^ k := by
  have hr := Nat.mod_lt n (Nat.two_pow_pos k)
  have hrep : encode n = (2 * 2 ^ k) * (n / 2 ^ k) + (2 * (n % 2 ^ k) + 1) := by
    calc
      encode n = 2 * (2 ^ k * (n / 2 ^ k) + n % 2 ^ k) + 1 := by rw [Nat.div_add_mod, encode]
      _ = _ := by rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [lookup, Nat.pow_succ', hrep, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

variable {k : Nat} {f : Nat → Nat} {a b : Nat → Int}

theorem translation_odd (T : BinaryTable k f a b) (r : Nat) :
    translation a b r % 2 = 1 := by
  have h := T.2.2.1 r
  unfold translation
  omega

theorem numerator_encode (T : BinaryTable k f a b) (n : Nat) :
    numerator k a b (encode n) = 4 * (f n : Int) + 2 := by
  have h := T.2.2.2 n
  unfold numerator translation
  rw [lookup_encode]
  simp only [encode, Int.natCast_add, Int.natCast_mul, Int.mul_add]
  rw [Int.mul_left_comm (a _)]
  omega

theorem numerator_mod_four (T : BinaryTable k f a b) (n : Nat) :
    numerator k a b (encode n) % 4 = 2 := by
  rw [numerator_encode T]
  omega

theorem g_even {x : Nat} (hx : x % 2 = 0) : g k a b x = x / 2 := by
  simp [g, hx]

theorem g_encode (T : BinaryTable k f a b) (n : Nat) :
    g k a b (encode n) = encode (f n) := by
  have h : 4 * (f n : Int) + 2 = 2 * (encode (f n) : Int) := by
    simp only [encode, Int.natCast_add, Int.natCast_mul]
    omega
  rw [g, ite_eq_right (by unfold encode; omega), numerator_encode T, h,
    Int.mul_ediv_cancel_left _ (by decide), Int.toNat_natCast]

theorem iterates (T : BinaryTable k f a b) (n t : Nat) :
    Nat.repeat (g k a b) t (encode n) = encode (Nat.repeat f t n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change g k a b (Nat.repeat (g k a b) t (encode n)) = encode (f (Nat.repeat f t n))
    rw [ih, g_encode T]

theorem returns_iff (T : BinaryTable k f a b) (n t : Nat) :
    Iff (Nat.repeat (g k a b) t (encode n) = encode n) (Nat.repeat f t n = n) := by
  rw [iterates T, encode_eq_iff]

def LeastPeriod (f : Nat → Nat) (n p : Nat) :=
  0 < p ∧ Nat.repeat f p n = n ∧ ∀ t, 0 < t → t < p → Nat.repeat f t n ≠ n

theorem least_period_iff (T : BinaryTable k f a b) (n p : Nat) :
    Iff (LeastPeriod (g k a b) (encode n) p) (LeastPeriod f n p) := by
  simp only [LeastPeriod, Ne, returns_iff T]

/- Shortcut examples -/

def shortcut (b : Int) (n : Nat) : Nat :=
  ite (n % 2 = 0) (n / 2) (((3 * (n : Int) + b) / 2).toNat)

def shortcutSlope (r : Nat) : Int := ite (r = 0) 1 3

def shortcutTranslation (b : Int) (r : Nat) : Int := ite (r = 0) 0 b

theorem shortcutTable (b : Int) (hodd : b % 2 = 1) (hbound : Int.neg 3 ≤ b) :
    BinaryTable 1 (shortcut b) shortcutSlope (shortcutTranslation b) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro r
    by_cases h : r = 0
    · simp [shortcutSlope, h]
    · simp [shortcutSlope, h]
  · intro r
    by_cases h : r = 0
    · simp [shortcutSlope, h]
    · simp [shortcutSlope, h]
  · intro n
    have hb : (0 : Int) - 3 ≤ b := hbound
    change 2 * (shortcut b n : Int) =
      ite (n % 2 = 0) 1 3 * n + ite (n % 2 = 0) 0 b
    unfold shortcut
    by_cases h : n % 2 = 0
    · simp only [ite_eq_left h, Int.one_mul, Int.add_zero]
      omega
    · simp only [ite_eq_right h]
      rw [Int.toNat_of_nonneg (by omega)]
      omega

def ordinary : Nat → Nat := g 1 shortcutSlope (shortcutTranslation 1)

def mirror : Nat → Nat := g 1 shortcutSlope (shortcutTranslation (Int.neg 1))

def plusFive : Nat → Nat := g 1 shortcutSlope (shortcutTranslation 5)

private theorem least_period_of_test (f : Nat → Nat) (n p : Nat) (hp : 0 < p)
    (hreturn : Nat.repeat f p n = n)
    (htest : ((List.range' 1 (p - 1)).all fun t => bne (Nat.repeat f t n) n) = true) :
    LeastPeriod f n p := by
  refine ⟨hp, hreturn, fun t ht hlt => ?_⟩
  have hmem : t ∈ List.range' 1 (p - 1) := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  simpa using List.all_eq_true.mp htest t hmem

theorem ordinary_cycle :
    (List.range 3).map (fun t => Nat.repeat ordinary t 3) =
      List.cons 3 (List.cons 5 (List.cons 3 List.nil)) ∧ LeastPeriod ordinary 3 2 :=
  ⟨by decide, least_period_of_test _ _ _ (by decide) (by decide) (by decide)⟩

theorem mirror_five_cycle :
    (List.range 4).map (fun t => Nat.repeat mirror t 11) =
      List.cons 11 (List.cons 15 (List.cons 21 (List.cons 11 List.nil))) ∧ LeastPeriod mirror 11 3 :=
  ⟨by decide, least_period_of_test _ _ _ (by decide) (by decide) (by decide)⟩

theorem mirror_seventeen_cycle :
    (List.range 12).map (fun t => Nat.repeat mirror t 35) =
      List.cons 35 (List.cons 51 (List.cons 75 (List.cons 111 (List.cons 165 (List.cons 83
        (List.cons 123 (List.cons 183 (List.cons 273 (List.cons 137 (List.cons 69
          (List.cons 35 List.nil))))))))))) ∧ LeastPeriod mirror 35 11 :=
  ⟨by decide, least_period_of_test _ _ _ (by decide) (by decide) (by decide)⟩

theorem plus_five_cycle :
    (List.range 4).map (fun t => Nat.repeat plusFive t 3) =
      List.cons 3 (List.cons 9 (List.cons 5 (List.cons 3 List.nil))) ∧ LeastPeriod plusFive 3 3 :=
  ⟨by decide, least_period_of_test _ _ _ (by decide) (by decide) (by decide)⟩

theorem encode_zero_fixed (T : BinaryTable k f a b) (h : f 0 = 0) : g k a b 1 = 1 := by
  change g k a b (encode 0) = encode 0
  rw [g_encode T, h]

theorem shortcut_zero_fixed (b : Int) (hodd : b % 2 = 1) (hbound : Int.neg 3 ≤ b) :
    g 1 shortcutSlope (shortcutTranslation b) 1 = 1 :=
  encode_zero_fixed (shortcutTable b hodd hbound) rfl

end Collatz.Polymaps.OddConjugacy
