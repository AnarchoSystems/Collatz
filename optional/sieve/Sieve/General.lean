import Sieve.Chain

/-! Hit counts for arbitrary integer coefficients (queue item F2, steps 3–4).

`hitsZ q A a` counts the choices ε ∈ {0,1}^n with q ∣ A + Σ ε_i a_i.
`hitsZ_close` gives the Fourier bound once every nonzero frequency has at
least m K-large residues among the f·a_i. `chains_large` supplies that
count from m disjoint exact chains, using `chain_large`. -/
namespace Collatz.SieveProof
open Complex ZMod Finset

/-- Number of choices with q ∣ A + Σ ε_i a_i. -/
noncomputable def hitsZ (q : ℕ) (A : ℤ) {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  #{ε : Fin n → Bool | ((A + ∑ i, ((ε i).toNat : ℤ) * a i : ℤ) : ZMod q) = 0}

/-- Character expansion of `hitsZ`. -/
lemma expandZ (q : ℕ) [NeZero q] (A : ℤ) {n : ℕ} (a : Fin n → ℤ) :
    (q:ℂ) * hitsZ q A a = ∑ f : ZMod q, stdAddChar (f*(A:ZMod q)) *
      ∏ i : Fin n, (1 + stdAddChar (f*(a i:ZMod q))) := by
  classical
  have orth (b : ZMod q) : ∑ f : ZMod q, stdAddChar (f*b) = if b = 0 then (q:ℂ) else 0 := by
    rw [AddChar.sum_mulShift b (isPrimitive_stdAddChar q)]; simp
  have lhs : (q:ℂ) * hitsZ q A a = ∑ ε : Fin n → Bool, ∑ f : ZMod q,
      stdAddChar (f*((A + ∑ i, ((ε i).toNat : ℤ) * a i : ℤ) : ZMod q)) := by
    simp only [orth, hitsZ]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [lhs, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  have term (ε : Fin n → Bool) : stdAddChar (f*((A + ∑ i, ((ε i).toNat : ℤ) * a i : ℤ) : ZMod q)) =
      stdAddChar (f*(A:ZMod q)) * ∏ i : Fin n, (if ε i then stdAddChar (f*(a i:ZMod q)) else 1) := by
    rw [show f*((A + ∑ i, ((ε i).toNat : ℤ) * a i : ℤ) : ZMod q) =
        f*(A:ZMod q) + ∑ i, (if ε i then f*(a i:ZMod q) else 0) by
      push_cast; rw [mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun i _ => ?_); cases ε i <;> simp]
    rw [AddChar.map_add_eq_mul, char_sum]
    congr 1; refine Finset.prod_congr rfl (fun i _ => ?_); split <;> simp
  simp only [term, ← Finset.mul_sum]
  congr 1
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset univ (fun (j : Fin n) (b : Bool) =>
    if b = true then stdAddChar (f*(a j:ZMod q)) else 1)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.sum_bool]; simp [add_comm]

lemma cosK_nonneg {K : ℕ} (hK : 2 ≤ K) : 0 ≤ Real.cos (Real.pi/K) := by
  have Kr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have pp := Real.pi_pos
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have : 0 ≤ Real.pi/K := by positivity
    linarith
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith

lemma cosK_le_one (K : ℕ) : Real.cos (Real.pi/K) ≤ 1 := Real.cos_le_one _

/-- A product with at least m K-large factors is at most 2^n cos(π/K)^m. -/
lemma prod_smallK {q : ℕ} [NeZero q] {K n m : ℕ} (hK : 2 ≤ K) (f : ZMod q) (a : Fin n → ℤ)
    (hm : m ≤ #{i : Fin n | LargeK K (f*(a i:ZMod q))}) :
    ‖∏ i : Fin n, (1 + stdAddChar (f*(a i:ZMod q)))‖ ≤ 2^n * Real.cos (Real.pi/K)^m := by
  classical
  set κK := Real.cos (Real.pi/K)
  have k0 := cosK_nonneg hK
  rw [norm_prod]
  have le : ∏ i : Fin n, ‖1 + stdAddChar (f*(a i:ZMod q))‖ ≤
      ∏ i : Fin n, (if LargeK K (f*(a i:ZMod q)) then 2*κK else 2) := by
    apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    intro i _
    split
    next hl => exact norm_one_add_char_K K hK _ hl
    · calc _ ≤ ‖(1:ℂ)‖ + ‖stdAddChar (f*(a i:ZMod q))‖ := norm_add_le _ _
        _ = 2 := by rw [stdAddChar_apply, Circle.norm_coe]; norm_num
  refine le.trans ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun i => LargeK K (f*(a i:ZMod q)))
  rw [card_univ, Fintype.card_fin] at hc
  set x := #{i : Fin n | LargeK K (f*(a i:ZMod q))}
  set y := #{i : Fin n | ¬ LargeK K (f*(a i:ZMod q))}
  have e : (2*κK)^x * 2^y = 2^n * κK^x := by rw [← hc, mul_pow, pow_add]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one k0 (cosK_le_one K) hm) (by positivity)

/-- **General hit bound.** If every nonzero frequency sees at least m
K-large residues, the hit count is within 2^n cos(π/K)^m of 2^n/q. -/
theorem hitsZ_close (q : ℕ) [NeZero q] (A : ℤ) {n : ℕ} (a : Fin n → ℤ) {K m : ℕ} (hK : 2 ≤ K)
    (hm : ∀ f : ZMod q, f ≠ 0 → m ≤ #{i : Fin n | LargeK K (f*(a i:ZMod q))}) :
    |(hitsZ q A a : ℝ) - 2^n/q| ≤ 2^n * Real.cos (Real.pi/K)^m := by
  classical
  have k0 := cosK_nonneg hK
  have qp : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have e := expandZ q A a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at e
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, one_add_one_eq_two, prod_const,
    card_univ, Fintype.card_fin] at e
  have bound : ‖∑ f ∈ univ.erase (0:ZMod q), stdAddChar (f*(A:ZMod q)) *
      ∏ i : Fin n, (1 + stdAddChar (f*(a i:ZMod q)))‖ ≤
      q * (2^n * Real.cos (Real.pi/K)^m) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ f ∈ univ.erase (0:ZMod q), 2^n * Real.cos (Real.pi/K)^m := by
          apply Finset.sum_le_sum; intro f hf
          rw [norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul]
          exact prod_smallK hK f a (hm f (Finset.ne_of_mem_erase hf))
      _ ≤ q * (2^n * Real.cos (Real.pi/K)^m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_erase_le (s := (univ : Finset (ZMod q))) (a := 0)
          rw [card_univ, ZMod.card] at this; exact_mod_cast this
  have key : (q:ℂ) * hitsZ q A a - 2^n = ((q*hitsZ q A a - 2^n : ℝ) : ℂ) := by push_cast; ring
  rw [show (q:ℂ) * hitsZ q A a = 2^n + (∑ f ∈ univ.erase (0:ZMod q), _) from e] at key
  have nb : |(q:ℝ)*hitsZ q A a - 2^n| ≤ q * (2^n * Real.cos (Real.pi/K)^m) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← key, add_sub_cancel_left]; exact bound
  rw [show (hitsZ q A a : ℝ) - 2^n/q = ((q:ℝ)*hitsZ q A a - 2^n)/q by field_simp, abs_div,
    abs_of_pos qp, div_le_iff₀ qp]
  linarith

/-- **Disjoint chains give large residues.** Chain j runs through the
indices φ j 0, …, φ j H, and distinct chains use distinct indices. If each
chain is exact with gap bound K, starts at a unit and carries more than q
in powers of 3, then each nonzero frequency sees at least m K-large residues. -/
theorem chains_large {q : ℕ} [NeZero q] {n m H K : ℕ} (hK : 2 ≤ K) (c3 : q.Coprime 3)
    (a : Fin n → ℤ) (φ : ℕ → ℕ → Fin n) (d e : ℕ → ℕ → ℕ)
    (disj : ∀ j j' i i', j < m → j' < m → i ≤ H → i' ≤ H → φ j i = φ j' i' → j = j')
    (rel : ∀ j < m, ∀ i < H, 3^(e j i) * a (φ j (i+1)) = 2^(d j i) * a (φ j i))
    (bound : ∀ j < m, ∀ i < H, 2^(d j i) + 3^(e j i) ≤ K)
    (unit : ∀ j < m, IsUnit ((a (φ j 0) : ℤ) : ZMod q))
    (big : ∀ j < m, q < 3^(∑ i ∈ range H, e j i))
    (f : ZMod q) (hf : f ≠ 0) :
    m ≤ #{i : Fin n | LargeK K (f*(a i:ZMod q))} := by
  classical
  have ex : ∀ j, j < m → ∃ i ≤ H, LargeK K (f * ((a (φ j i) : ℤ) : ZMod q)) := fun j hj =>
    chain_large K hK c3 f hf (fun i => a (φ j i)) (d j) (e j) H (rel j hj) (bound j hj)
      (unit j hj) (big j hj)
  let ψ : ℕ → ℕ := fun j => if h : j < m then Classical.choose (ex j h) else 0
  have spec : ∀ j (h : j < m), ψ j ≤ H ∧ LargeK K (f * ((a (φ j (ψ j)) : ℤ) : ZMod q)) := by
    intro j h; simp only [ψ, h, dite_true]; exact Classical.choose_spec (ex j h)
  have card := Finset.card_le_card_of_injOn (fun j => φ j (ψ j)) (s := range m)
    (t := {i : Fin n | LargeK K (f*(a i:ZMod q))}) ?_ ?_
  · simpa using card
  · intro j hj
    have hj' : j < m := by simpa using hj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact (spec j hj').2
  · intro j hj k hk h
    have hj' : j < m := by simpa using hj
    have hk' : k < m := by simpa using hk
    exact disj j k _ _ hj' hk' (spec j hj').1 (spec k hk').1 h

end Collatz.SieveProof
