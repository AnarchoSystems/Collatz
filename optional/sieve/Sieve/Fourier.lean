import Mathlib
import Collatz.Combined

/-! Section 3 of Collatz/A5.md: Fourier bound for the pair sums. -/
namespace Collatz.SieveProof
open Complex ZMod Finset

noncomputable def κ : ℝ := Real.cos (Real.pi/8)

lemma κ_lt_one : κ < 1 := by
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos])
    (show (0:ℝ) < Real.pi/8 by positivity)
  simpa [κ] using this

lemma κ_pos : 0 < κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- |cos u| ≤ cos(π/8) on [π/8, 7π/8]. -/
lemma abs_cos_le {u : ℝ} (h1 : Real.pi/8 ≤ u) (h2 : u ≤ 7*Real.pi/8) : |Real.cos u| ≤ κ := by
  have pp := Real.pi_pos
  rw [abs_le]
  constructor
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
    rw [show 7*Real.pi/8 = Real.pi - Real.pi/8 by ring, Real.cos_pi_sub] at this
    unfold κ; linarith
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1

lemma norm_one_add_exp (θ : ℝ) : ‖1 + exp (I*θ)‖ = 2*|Real.cos (θ/2)| := by
  have e : 1 + exp (I*θ) = -(exp (I*((θ+Real.pi : ℝ))) - 1) := by
    push_cast
    rw [mul_add, Complex.exp_add, show I*(Real.pi:ℂ) = Real.pi*I by ring, Complex.exp_pi_mul_I]
    ring
  rw [e, norm_neg, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, show (θ+Real.pi)/2 = θ/2 + Real.pi/2 by ring, Real.sin_add_pi_div_two]
  norm_num

lemma norm_one_add_char (q : ℕ) [NeZero q] (y : ZMod q) (h1 : q ≤ 8*y.val) (h2 : 8*y.val ≤ 7*q) :
    ‖1 + stdAddChar y‖ ≤ 2*κ := by
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [stdAddChar_apply, toCircle_apply]
  have : (2 * ↑Real.pi * I * ↑y.val / ↑q : ℂ) = I * ((2*Real.pi*y.val/q : ℝ)) := by
    push_cast; ring
  rw [this, norm_one_add_exp]
  have hv1 : (q:ℝ) ≤ 8*y.val := by exact_mod_cast h1
  have hv2 : 8*(y.val:ℝ) ≤ 7*q := by exact_mod_cast h2
  have := abs_cos_le (u := 2*Real.pi*y.val/q/2)
    (by rw [le_div_iff₀ (by norm_num), le_div_iff₀ qp]; nlinarith [Real.pi_pos])
    (by rw [div_le_iff₀ (by norm_num), div_le_iff₀ qp]; nlinarith [Real.pi_pos])
  linarith

def coef (n i : ℕ) : ℕ := 4^i*3^(n-1-i)

def pairSum (n : ℕ) (ε : Fin n → Bool) : ℕ := ∑ i, (ε i).toNat * coef n i

/-- Number of pair choices with q ∣ A + U·S(ε). -/
noncomputable def hits (q U A n : ℕ) : ℕ :=
  #{ε : Fin n → Bool | ((A + U*pairSum n ε : ℕ) : ZMod q) = 0}

lemma char_sum {ι : Type*} (s : Finset ι) {q : ℕ} (ψ : AddChar (ZMod q) ℂ) (g : ι → ZMod q) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Character expansion of the hit count. -/
lemma expand (q U A n : ℕ) [NeZero q] :
    (q:ℂ) * hits q U A n = ∑ f : ZMod q, stdAddChar (f*(A:ZMod q)) *
      ∏ i : Fin n, (1 + stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q))) := by
  classical
  have orth (b : ZMod q) : ∑ f : ZMod q, stdAddChar (f*b) = if b = 0 then (q:ℂ) else 0 := by
    rw [AddChar.sum_mulShift b (isPrimitive_stdAddChar q)]; simp
  have lhs : (q:ℂ) * hits q U A n = ∑ ε : Fin n → Bool, ∑ f : ZMod q,
      stdAddChar (f*((A + U*pairSum n ε : ℕ) : ZMod q)) := by
    simp only [orth, hits]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  have term (ε : Fin n → Bool) : stdAddChar (f*((A + U*pairSum n ε : ℕ) : ZMod q)) =
      stdAddChar (f*(A:ZMod q)) * ∏ i : Fin n, (if ε i then stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q)) else 1) := by
    rw [show f*((A + U*pairSum n ε : ℕ) : ZMod q) = f*(A:ZMod q) + ∑ i, (if ε i then f*(U:ZMod q)*(coef n i:ZMod q) else 0) by
      simp only [pairSum]; push_cast; rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_); cases ε i <;> simp; ring]
    rw [AddChar.map_add_eq_mul, char_sum]
    congr 1; refine Finset.prod_congr rfl (fun i _ => ?_); split <;> simp
  simp only [term, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset univ (fun (j : Fin n) (b : Bool) =>
    if b = true then stdAddChar (f*(U:ZMod q)*(coef n j:ZMod q)) else 1)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool]; simp [add_comm]

section block
variable {q : ℕ} [NeZero q]

/-- Centered representative in (−q/2, q/2]. -/
def centered (y : ZMod q) : ℤ := if 2*y.val ≤ q then y.val else (y.val:ℤ) - q

lemma centered_cast (y : ZMod q) : ((centered y : ℤ) : ZMod q) = y := by
  unfold centered; split <;> simp

def Large (y : ZMod q) : Prop := q ≤ 8*y.val ∧ 8*y.val ≤ 7*q

instance (y : ZMod q) : Decidable (Large y) := by unfold Large; infer_instance

lemma small_of_not_large (y : ZMod q) (h : ¬ Large y) :
    -(q:ℤ) < 8*centered y ∧ 8*centered y < q := by
  have qp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have lt := ZMod.val_lt y
  unfold Large at h; unfold centered
  split <;> omega

lemma unit_mul_ne {f u : ZMod q} (hf : f ≠ 0) (hu : IsUnit u) : f*u ≠ 0 := by
  intro h; apply hf
  calc f = f*u*hu.unit⁻¹.val := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    _ = 0 := by rw [h, zero_mul]

/-- Among H+1 consecutive coefficients some residue is large. -/
lemma block_large {U n H s : ℕ} {f : ZMod q} (hf : f ≠ 0) (cU : q.Coprime U)
    (c2 : q.Coprime 2) (c3 : q.Coprime 3) (hH : q*3^H < 4^H) (hs : s+H < n) :
    ∃ i, s ≤ i ∧ i ≤ s+H ∧ Large (f*(U:ZMod q)*(coef n i:ZMod q)) := by
  by_contra no
  push Not at no
  let y : ℕ → ZMod q := fun i => f*(U:ZMod q)*(coef n i:ZMod q)
  let r : ℕ → ℤ := fun j => centered (y (s+j))
  have small : ∀ j ≤ H, -(q:ℤ) < 8*r j ∧ 8*r j < q := fun j hj =>
    small_of_not_large _ (no (s+j) (by omega) (by omega))
  have recur : ∀ j < H, (q:ℤ) ∣ 3*r (j+1) - 4*r j := by
    intro j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [r, centered_cast]
    have e := PairSums.coefficients 1 n (s+j) (by omega)
    simp only [Nat.one_mul] at e
    have e' : (3:ZMod q)*(coef n (s+j+1)) = 4*(coef n (s+j)) := by
      have := congrArg (Nat.cast : ℕ → ZMod q) e
      push_cast at this; unfold coef; push_cast; exact this
    simp only [y, show s+(j+1) = s+j+1 by omega]
    linear_combination (f*(U:ZMod q))*e'
  have b := PairSums.block r H small recur
  have nz : r 0 ≠ 0 := by
    intro z
    have : ((r 0 : ℤ) : ZMod q) = y s := by simp [r, centered_cast]
    rw [z] at this
    have unit : IsUnit ((U:ZMod q)*(coef n s:ZMod q)) := by
      apply IsUnit.mul
      · exact (ZMod.isUnit_iff_coprime U q).mpr cU.symm
      · apply (ZMod.isUnit_iff_coprime _ q).mpr
        unfold coef
        have c4 : Nat.Coprime 4 q := by simpa using (c2.pow_right 2).symm
        exact (Nat.Coprime.mul_right (Nat.Coprime.pow_left _ c4).symm
          (Nat.Coprime.pow_left _ c3.symm).symm).symm
    exact unit_mul_ne hf unit (by simp [y, mul_assoc] at this ⊢; exact this.symm)
  have hb := congrArg abs b
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 3^H),
    abs_of_pos (by positivity : (0:ℤ) < 4^H)] at hb
  have h1 : 1 ≤ |r 0| := Int.one_le_abs nz
  have h2 := small H le_rfl
  have h3 : |r H| < q := by rw [abs_lt]; omega
  have hH' : (q:ℤ)*3^H < 4^H := by exact_mod_cast hH
  have : (3:ℤ)^H*|r H| < 3^H*q := mul_lt_mul_of_pos_left h3 (by positivity)
  have : (4:ℤ)^H ≤ 4^H*|r 0| := le_mul_of_one_le_right (by positivity) h1
  linarith [mul_comm (q:ℤ) (3^H)]

omit [NeZero q] in
lemma many_large {U n H : ℕ} {f : ZMod q} [NeZero q] (hf : f ≠ 0) (cU : q.Coprime U)
    (c2 : q.Coprime 2) (c3 : q.Coprime 3) (hH : q*3^H < 4^H) :
    n/(H+1) ≤ #{i ∈ range n | Large (f*(U:ZMod q)*(coef n i:ZMod q))} := by
  classical
  have ex : ∀ j, j < n/(H+1) → ∃ i, j*(H+1) ≤ i ∧ i ≤ j*(H+1)+H ∧
      Large (f*(U:ZMod q)*(coef n i:ZMod q)) := by
    intro j hj
    apply block_large hf cU c2 c3 hH
    have : (j+1)*(H+1) ≤ n := Nat.mul_le_of_le_div (H+1) (j+1) n hj
    rw [Nat.succ_mul] at this; omega
  let φ : ℕ → ℕ := fun j => if h : j < n/(H+1) then Classical.choose (ex j h) else 0
  have spec : ∀ j (h : j < n/(H+1)), j*(H+1) ≤ φ j ∧ φ j ≤ j*(H+1)+H ∧
      Large (f*(U:ZMod q)*(coef n (φ j):ZMod q)) := by
    intro j h; simp only [φ, dif_pos h]; exact Classical.choose_spec (ex j h)
  have card := Finset.card_le_card_of_injOn φ (s := range (n/(H+1)))
    (t := {i ∈ range n | Large (f*(U:ZMod q)*(coef n i:ZMod q))}) ?_ ?_
  · simpa using card
  · intro j hj
    have hj' : j < n/(H+1) := by simpa using hj
    obtain ⟨a,b,c⟩ := spec j hj'
    have : (j+1)*(H+1) ≤ n := Nat.mul_le_of_le_div (H+1) (j+1) n hj'
    simp only [coe_filter, mem_range, Set.mem_setOf_eq]
    exact ⟨by rw [Nat.succ_mul] at this; omega, c⟩
  · intro j hj k hk e
    have hj' : j < n/(H+1) := by simpa using hj
    have hk' : k < n/(H+1) := by simpa using hk
    obtain ⟨a,b,_⟩ := spec j hj'
    obtain ⟨c,d,_⟩ := spec k hk'
    rw [e] at a b
    have h1 : φ k / (H+1) = j := Nat.div_eq_of_lt_le a (by rw [Nat.succ_mul]; omega)
    have h2 : φ k / (H+1) = k := Nat.div_eq_of_lt_le c (by rw [Nat.succ_mul]; omega)
    omega

end block

/-- The product over the pairs of a nonzero frequency is exponentially small. -/
lemma prod_small {q U n H : ℕ} [NeZero q] {f : ZMod q} (hf : f ≠ 0) (cU : q.Coprime U)
    (c2 : q.Coprime 2) (c3 : q.Coprime 3) (hH : q*3^H < 4^H) :
    ‖∏ i : Fin n, (1 + stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q)))‖ ≤ 2^n * κ^(n/(H+1)) := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 + stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q))) n,
    norm_prod]
  let L := {i ∈ range n | Large (f*(U:ZMod q)*(coef n i:ZMod q))}
  have le : ∏ i ∈ range n, ‖1 + stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q))‖ ≤
      ∏ i ∈ range n, (if Large (f*(U:ZMod q)*(coef n i:ZMod q)) then 2*κ else 2) := by
    apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    intro i _
    split
    next hl => exact norm_one_add_char q _ hl.1 hl.2
    · calc _ ≤ ‖(1:ℂ)‖ + ‖stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q))‖ := norm_add_le _ _
        _ = 2 := by rw [stdAddChar_apply, Circle.norm_coe]; norm_num
  refine le.trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := range n)
    (p := fun i => Large (f*(U:ZMod q)*(coef n i:ZMod q)))
  rw [card_range] at hc
  have m := many_large (n := n) hf cU c2 c3 hH
  set a := #{i ∈ range n | Large (f*(U:ZMod q)*(coef n i:ZMod q))}
  set b := #{i ∈ range n | ¬ Large (f*(U:ZMod q)*(coef n i:ZMod q))}
  have e : (2*κ)^a * 2^b = 2^n * κ^a := by rw [← hc, mul_pow, pow_add]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one κ_pos.le κ_lt_one.le m) (by positivity)

/-- **Section 3 of A5.md.** The hit count is within 2^n κ^⌊n/(H+1)⌋ of 2^n/q. -/
theorem hits_close (q U A n H : ℕ) [NeZero q] (cU : q.Coprime U)
    (c2 : q.Coprime 2) (c3 : q.Coprime 3) (hH : q*3^H < 4^H) :
    |(hits q U A n : ℝ) - 2^n/q| ≤ 2^n * κ^(n/(H+1)) := by
  classical
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have e := expand q U A n
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at e
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, one_add_one_eq_two, prod_const,
    card_univ, Fintype.card_fin] at e
  have bound : ‖∑ f ∈ univ.erase (0:ZMod q), stdAddChar (f*(A:ZMod q)) *
      ∏ i : Fin n, (1 + stdAddChar (f*(U:ZMod q)*(coef n i:ZMod q)))‖ ≤ q * (2^n * κ^(n/(H+1))) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ f ∈ univ.erase (0:ZMod q), 2^n * κ^(n/(H+1)) := by
          apply Finset.sum_le_sum; intro f hf
          rw [norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul]
          exact prod_small (Finset.ne_of_mem_erase hf) cU c2 c3 hH
      _ ≤ q * (2^n * κ^(n/(H+1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity [κ_pos])
          have := Finset.card_erase_le (s := (univ : Finset (ZMod q))) (a := 0)
          rw [card_univ, ZMod.card] at this; exact_mod_cast this
  have key : (q:ℂ) * hits q U A n - 2^n = ((q*hits q U A n - 2^n : ℝ) : ℂ) := by push_cast; ring
  rw [show (q:ℂ) * hits q U A n = 2^n + (∑ f ∈ univ.erase (0:ZMod q), _) from e] at key
  have nb : |(q:ℝ)*hits q U A n - 2^n| ≤ q * (2^n * κ^(n/(H+1))) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← key, add_sub_cancel_left]; exact bound
  rw [show (hits q U A n : ℝ) - 2^n/q = ((q:ℝ)*hits q U A n - 2^n)/q by field_simp, abs_div,
    abs_of_pos qp, div_le_iff₀ qp]
  linarith


end Collatz.SieveProof
