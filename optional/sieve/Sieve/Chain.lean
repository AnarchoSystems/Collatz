import Sieve.Fourier

/-! Fourier decay for general coefficient chains (queue item F2, step 3).

If consecutive coefficients satisfy 3^(e_i) c_(i+1) = 2^(d_i) c_i exactly
and 2^(d_i) + 3^(e_i) ≤ K, then small centered residues of f·c_i obey the
same relation exactly. If 3^(Σ e_i) > q, divisibility by 3 forces some
residue in the chain to be large, |r| ≥ q/K. Each large residue costs a
factor 2cos(π/K) < 2 in the character product. For the A5 pairs
(d=2, e=1, K=7) the chain needs only about log₃ q steps, against
log_(4/3) q in `block_large`. -/
namespace Collatz.SieveProof
open Complex ZMod Finset

/-- |cos u| ≤ cos(π/K) on [π/K, π − π/K]. -/
lemma abs_cos_le_K {K : ℝ} (hK : 2 ≤ K) {u : ℝ} (h1 : Real.pi/K ≤ u) (h2 : u ≤ Real.pi - Real.pi/K) :
    |Real.cos u| ≤ Real.cos (Real.pi/K) := by
  have pp := Real.pi_pos
  have k0 : 0 < K := by linarith
  have pk : 0 ≤ Real.pi/K := by positivity
  have pk2 : Real.pi/K ≤ Real.pi/2 := by
    rw [div_le_div_iff₀ k0 (by norm_num)]; nlinarith
  rw [abs_le]
  constructor
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    rw [Real.cos_pi_sub] at this
    linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi pk (by linarith) h1

variable {q : ℕ} [NeZero q]

def LargeK (K : ℕ) (y : ZMod q) : Prop := q ≤ K*y.val ∧ K*y.val ≤ (K-1)*q

instance (K : ℕ) (y : ZMod q) : Decidable (LargeK K y) := by unfold LargeK; infer_instance

lemma norm_one_add_char_K (K : ℕ) (hK : 2 ≤ K) (y : ZMod q) (h : LargeK K y) :
    ‖1 + stdAddChar y‖ ≤ 2*Real.cos (Real.pi/K) := by
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have Kr : (2:ℝ) ≤ K := by exact_mod_cast hK
  rw [stdAddChar_apply, toCircle_apply]
  have : (2 * ↑Real.pi * I * ↑y.val / ↑q : ℂ) = I * ((2*Real.pi*y.val/q : ℝ)) := by
    push_cast; ring
  rw [this, norm_one_add_exp]
  have hv1 : (q:ℝ) ≤ K*y.val := by exact_mod_cast h.1
  have hv2 : (K:ℝ)*y.val ≤ (K-1)*q := by
    have := h.2
    have e : ((K-1 : ℕ) : ℝ) = K - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← e]; exact_mod_cast this
  have pp := Real.pi_pos
  have k0 : (0:ℝ) < K := by linarith
  have e1 : 2*Real.pi*y.val/q/2 = Real.pi*y.val/q := by ring
  have g1 : Real.pi/K ≤ 2*Real.pi*y.val/q/2 := by
    rw [e1, div_le_div_iff₀ k0 qp]; nlinarith [mul_le_mul_of_nonneg_left hv1 pp.le]
  have g2 : 2*Real.pi*y.val/q/2 ≤ Real.pi - Real.pi/K := by
    rw [e1, show Real.pi - Real.pi/K = Real.pi*(K-1)/K by field_simp, div_le_div_iff₀ qp k0]
    nlinarith [mul_le_mul_of_nonneg_left hv2 pp.le]
  have := abs_cos_le_K Kr g1 g2
  linarith

lemma small_of_not_largeK {K : ℕ} (hK : 2 ≤ K) (y : ZMod q) (h : ¬ LargeK K y) :
    -(q:ℤ) < K*centered y ∧ (K:ℤ)*centered y < q := by
  have lt := ZMod.val_lt y
  unfold LargeK at h; unfold centered
  push Not at h
  obtain ⟨K', rfl⟩ : ∃ K', K = K'+2 := ⟨K-2, by omega⟩
  rw [show K'+2-1 = K'+1 by omega] at h
  split
  · rename_i hv
    have A : (K'+2)*y.val < q := by
      by_contra hc; push Not at hc
      have := h hc
      nlinarith
    have : (0:ℤ) ≤ ((K'+2:ℕ):ℤ)*(y.val:ℤ) := by positivity
    have A' : ((K'+2:ℕ):ℤ)*(y.val:ℤ) < q := by exact_mod_cast A
    constructor <;> omega
  · rename_i hv
    have B : (K'+2)*q < q + (K'+2)*y.val := by
      by_contra hc; push Not at hc
      have h1 : q ≤ (K'+2)*y.val := by nlinarith
      have := h h1
      nlinarith
    have B' : ((K'+2:ℕ):ℤ)*q < q + ((K'+2:ℕ):ℤ)*y.val := by exact_mod_cast B
    have C' : ((K'+2:ℕ):ℤ)*(y.val:ℤ) < ((K'+2:ℕ):ℤ)*q := by
      have : y.val < q := lt
      have : (K'+2)*y.val < (K'+2)*q := Nat.mul_lt_mul_of_pos_left this (by omega)
      exact_mod_cast this
    constructor
    · rw [mul_sub]; linarith
    · rw [mul_sub]; have : (0:ℤ) ≤ q := by positivity
      linarith

/-- **Chain lemma.** Exact chains with enough powers of 3 contain a large residue. -/
theorem chain_large (K : ℕ) (hK : 2 ≤ K) (c3 : q.Coprime 3) (f : ZMod q) (hf : f ≠ 0)
    (c : ℕ → ℤ) (d e : ℕ → ℕ) (H : ℕ)
    (rel : ∀ i < H, 3^(e i) * c (i+1) = 2^(d i) * c i)
    (bound : ∀ i < H, 2^(d i) + 3^(e i) ≤ K)
    (unit : IsUnit ((c 0 : ℤ) : ZMod q)) (big : q < 3^(∑ i ∈ range H, e i)) :
    ∃ i ≤ H, LargeK K (f * ((c i : ℤ) : ZMod q)) := by
  by_contra hno
  push Not at hno
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set r : ℕ → ℤ := fun i => centered (f * ((c i : ℤ) : ZMod q)) with hr
  have sm : ∀ i ≤ H, -(q:ℤ) < K*r i ∧ (K:ℤ)*r i < q := fun i hi =>
    small_of_not_largeK hK _ (hno i hi)
  -- exact relation between consecutive residues
  have step : ∀ i < H, 3^(e i) * r (i+1) = 2^(d i) * r i := by
    intro i hi
    have cong : (((3^(e i) * r (i+1) - 2^(d i) * r i : ℤ)) : ZMod q) = 0 := by
      push_cast
      simp only [hr, centered_cast]
      have := congrArg (fun z : ℤ => (z : ZMod q)) (rel i hi)
      push_cast at this
      rw [mul_left_comm, this]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at cong
    obtain ⟨m, hm⟩ := cong
    have s1 := sm i hi.le
    have s2 := sm (i+1) hi
    have b := bound i hi
    have bz : ((2^(d i) : ℕ) : ℤ) + ((3^(e i) : ℕ) : ℤ) ≤ K := by exact_mod_cast b
    push_cast at bz
    have p2 : (0:ℤ) < 2^(d i) := by positivity
    have p3 : (0:ℤ) < 3^(e i) := by positivity
    -- |3^e r' − 2^d r| < q
    have lt1 : (K:ℤ) * (3^(e i) * r (i+1) - 2^(d i) * r i) < K * q := by
      nlinarith [mul_lt_mul_of_pos_left s2.2 p3, mul_lt_mul_of_pos_left s1.1 p2,
        mul_lt_mul_of_pos_left s2.1 p3, mul_lt_mul_of_pos_left s1.2 p2]
    have lt2 : (K:ℤ) * (-(q:ℤ)) < K * (3^(e i) * r (i+1) - 2^(d i) * r i) := by
      nlinarith [mul_lt_mul_of_pos_left s2.2 p3, mul_lt_mul_of_pos_left s1.1 p2,
        mul_lt_mul_of_pos_left s2.1 p3, mul_lt_mul_of_pos_left s1.2 p2]
    have K0 : (0:ℤ) < K := by exact_mod_cast (by omega : 0 < K)
    have a1 := lt_of_mul_lt_mul_left lt1 K0.le
    have a2 := lt_of_mul_lt_mul_left lt2 K0.le
    rw [hm] at a1 a2
    have qz : (0:ℤ) < q := by exact_mod_cast qp
    have : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have : (q:ℤ)*m ≤ -q := by nlinarith
        linarith
      · exact h
      · have : (q:ℤ) ≤ q*m := by nlinarith
        linarith
    rw [this, mul_zero] at hm
    linarith
  -- telescoping: 3^(E n) r n = 2^(D n) r 0
  have tele : ∀ n ≤ H, 3^(∑ i ∈ range n, e i) * r n = 2^(∑ i ∈ range n, d i) * r 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, sum_range_succ, pow_add, pow_add]
      calc 3^(∑ i ∈ range n, e i) * 3^(e n) * r (n+1)
          = 3^(∑ i ∈ range n, e i) * (3^(e n) * r (n+1)) := by ring
        _ = 3^(∑ i ∈ range n, e i) * (2^(d n) * r n) := by rw [step n (by omega)]
        _ = 2^(d n) * (3^(∑ i ∈ range n, e i) * r n) := by ring
        _ = 2^(d n) * (2^(∑ i ∈ range n, d i) * r 0) := by rw [ih (by omega)]
        _ = _ := by ring
  have T := tele H le_rfl
  -- 3^E divides r 0
  have dv : (3:ℤ)^(∑ i ∈ range H, e i) ∣ r 0 := by
    have h1 : (3:ℤ)^(∑ i ∈ range H, e i) ∣ 2^(∑ i ∈ range H, d i) * r 0 := ⟨r H, by rw [← T]⟩
    have cop : IsCoprime ((3:ℤ)^(∑ i ∈ range H, e i)) (2^(∑ i ∈ range H, d i)) := by
      apply IsCoprime.pow
      exact ⟨1, -1, by norm_num⟩
    exact cop.dvd_of_dvd_mul_left h1
  -- r 0 ≠ 0
  have r0 : r 0 ≠ 0 := by
    intro z
    have : f * ((c 0 : ℤ) : ZMod q) = 0 := by
      rw [← centered_cast (f * ((c 0 : ℤ) : ZMod q))]
      simp only [hr] at z
      rw [z]; simp
    exact unit_mul_ne hf unit this
  have le := Int.le_of_dvd (abs_pos.2 r0) ((dvd_abs _ _).2 dv)
  have s0 := sm 0 (Nat.zero_le _)
  have K0 : (1:ℤ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have ab : |r 0| < q := by
    rw [abs_lt]; constructor <;> nlinarith
  have bz : ((q:ℕ):ℤ) < ((3^(∑ i ∈ range H, e i) : ℕ) : ℤ) := by exact_mod_cast big
  push_cast at bz
  linarith

end Collatz.SieveProof
