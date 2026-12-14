import Mathlib
import Sieve.DyadicSupport
import Collatz.Factors

namespace Collatz.Moving
open Finset

variable {x k t h : ℕ}

/-- A window ending at a high value at least as large as its start.
Only the values strictly before the endpoint supply primes. -/
theorem incoming_count (px : 0<x) (high : 4^(2^k) ≤ run x (2^k))
    (rise : x ≤ run x (2^k)) :
    2^k ≤ 4*(k+2)*(lap 0 x (2^k)).card := by
  let M := run x (2^k)
  let S := lap 0 x (2^k)
  have pm : 1<M := (Nat.one_lt_pow (Nat.two_pow_pos k).ne' (by decide : 1<4)).trans_le high
  have two : 2^(2^k) ≤ M := (Nat.pow_le_pow_left (by decide : 2≤4) _).trans high
  have lo : M ^ (slots 0 x (2^k)).card ≤
      (∏ i ∈ slots 0 x (2^k), value 0 x i)^2 := by
    rw [← prod_const,← prod_pow]
    apply prod_le_prod
    intro i hi
    have l := (mem_range.mp (mem_filter.mp hi).1).le
    have a : M ≤ 2^(2^k)*value 0 x i := by
      have g := value_bound 0 (run x i) (2^k-i)
      simp only [value,← run_add, Nat.add_sub_of_le l, Nat.add_zero, Nat.zero_add, Nat.one_mul] at g
      simp only [value,Nat.add_zero,Nat.zero_add,Nat.one_mul]
      exact g.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le (2^k) i)))
    have b : 2^(2^k) ≤ value 0 x i := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (2^k))
      rw [← pow_two,← pow_mul,mul_comm (2^k),pow_mul]
      exact high.trans a
    rw [pow_two]
    exact a.trans (Nat.mul_le_mul_right _ b)
  have ps : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp a).1
  have cov : ∀ i<2^k, (value 0 x i).primeFactors ⊆ S := by
    intro i hi p hp
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,hp⟩
  have cap : 3^(k*2^k)*(2^(2^k)*value 0 x 0) ≤ M^(k+2) := by
    rw [mul_comm k,pow_mul,pow_add,pow_two]
    have a : value 0 x 0 ≤ M := by simp [value,run]; exact rise
    exact Nat.mul_le_mul (Nat.pow_le_pow_left
      ((Nat.pow_le_pow_left (by decide : 3≤4) _).trans high) _) (Nat.mul_le_mul two a)
  have count : (slots 0 x (2^k)).card ≤ (k+2)*2*S.card := by
    apply (Nat.pow_le_pow_iff_right pm).mp
    apply lo.trans
    apply (Nat.pow_le_pow_left (volume px (by decide : 0≤1) S ps cov) 2).trans
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left cap _) _).trans
    rw [← pow_mul,← pow_mul,show (k+2)*(S.card*2)=(k+2)*2*S.card by ring]
  rw [slots,odd_card] at count
  have l : 2^k ≤ 2*odds x (2^k) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ rise).trans
      (cost_steps px _)) px
  change 2^k ≤ 4*(k+2)*S.card
  exact l.trans ((Nat.mul_le_mul_left 2 count).trans (by apply le_of_eq; ring))

private theorem record_cost (px : 0<x) {j : ℕ} (long : 2^k≤j)
    (high : 4^(2^k) ≤ run x j) (peak : ∀ i≤j, run x i ≤ run x j)
    (cover : ∀ i<j, (value 0 x i).primeFactors ⊆ lap 0 x t) :
    2^k ≤ 4*(k+2)*(lap 0 x t).card := by
  let a := j-2^k
  have endeq : run (run x a) (2^k) = run x j := by
    rw [← run_add, Nat.sub_add_cancel long]
  have rise := peak a (Nat.sub_le ..)
  rw [← endeq] at high rise
  have bound := incoming_count (run_pos x a px) high rise
  have sub : lap 0 (run x a) (2^k) ⊆ lap 0 x t := by
    intro p hp
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hp
    have := mem_range.mp hi
    apply cover (a+i) (by unfold a; omega)
    unfold value at e
    unfold value
    rwa [run_add]
  exact bound.trans (Nat.mul_le_mul_left _ (card_le_card sub))

private theorem wrap_value (ret : run x t=x) (i : ℕ) :
    run x i = run x (i%t) := by
  have h : run x (t*(i/t)+i%t) = run x (i%t) := by
    rw [run_add,run_cycle x t _ ret]
  rw [Nat.add_comm,Nat.mod_add_div] at h
  exact h

/-- A cyclic maximum can be approached from a full incoming window,
even if the chosen phase occurs near the start of the displayed lap. -/
theorem peak_cycle (px : 0<x) (pt : 0<t) (ret : run x t=x)
    (high : ∃ i, i<t ∧ 4^(2^k) ≤ run x i) :
    2^k ≤ 4*(k+2)*(lap 0 x t).card := by
  obtain ⟨u,hu,large⟩ := high
  obtain ⟨m,_,mx⟩ := exists_max_image (range t) (run x) ⟨u,mem_range.mpr hu⟩
  let j := t*(2^k)+m
  have e : run x j = run x m := by unfold j; rw [run_add,run_cycle x t _ ret]
  have long : 2^k≤j := (Nat.le_mul_of_pos_left _ pt).trans (Nat.le_add_right ..)
  apply record_cost px long
  · rw [e]
    exact large.trans (mx u (mem_range.mpr hu))
  · intro i _
    rw [e,wrap_value ret i]
    exact mx _ (mem_range.mpr (Nat.mod_lt i pt))
  · intro i _ p hp
    apply mem_biUnion.mpr
    refine ⟨i%t,mem_range.mpr (Nat.mod_lt i pt),?_⟩
    unfold value at hp
    unfold value
    rw [wrap_value ret i] at hp
    exact hp

/-- A high prefix maximum has enough history if it lies above the
entire range reachable in fewer than 2^k steps from the initial state. -/
theorem peak_prefix (px : 0<x) (high : ∃ i, i<t ∧ 4^(2^k) ≤ run x i ∧
    2^(2^k)*x ≤ run x i) :
    2^k ≤ 4*(k+2)*(lap 0 x t).card := by
  obtain ⟨u,hu,large,far⟩ := high
  obtain ⟨j,hj,mx⟩ := exists_max_image (range t) (run x) ⟨u,mem_range.mpr hu⟩
  have jt := mem_range.mp hj
  have reach : run x j ≤ 2^j*x := by
    have e := value_bound 0 x j
    simp [value,run] at e
    exact e
  have up := mx u (mem_range.mpr hu)
  have long : 2^k ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (Nat.le_of_mul_le_mul_right (far.trans (up.trans reach)) px)
  apply record_cost px long (large.trans up)
  · intro i hi
    exact mx i (mem_range.mpr (by omega))
  · intro i hi p hp
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hp⟩

/-- A peak of h bits forces a prime count on the full lap or prefix.
For a prefix the initial state must fit below the half-height scale. -/
theorem peak_bits (px : 0<x) (hh : 2≤h)
    (boundary : run x t=x ∨ x≤2^(h/2)) (high : ∃ i, i<t ∧ 2^h ≤ run x i) :
    h ≤ 16*(Nat.log 2 h+2)*(lap 0 x t).card := by
  let k := Nat.log 2 (h/2)
  have sm : 2^k ≤ h/2 := Nat.pow_log_le_self _ (by omega)
  have lg : h/2 < 2^k*2 := by
    have a := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (h/2)
    rw [pow_succ] at a
    exact a
  obtain ⟨i,hi,large⟩ := high
  have a : 4^(2^k) ≤ run x i := by
    rw [show (4:ℕ)=2^2 by decide,← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 2*2^k≤h)).trans large
  have count : 2^k ≤ 4*(k+2)*(lap 0 x t).card := by
    rcases boundary with ret|start
    · exact peak_cycle px (by omega) ret ⟨i,hi,a⟩
    · apply peak_prefix px
      refine ⟨i,hi,a,?_⟩
      apply (Nat.mul_le_mul_left _ start).trans
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : 2^k+h/2≤h)).trans large
  have kl : k≤Nat.log 2 h := Nat.log_mono_right (by omega : h/2≤h)
  calc
    h ≤ 4*2^k := by omega
    _ ≤ 4*(4*(k+2)*(lap 0 x t).card) := Nat.mul_le_mul_left _ count
    _ = 16*(k+2)*(lap 0 x t).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- If the prime budget is too small to reach h bits, the first t
distinct states have pairwise different length-h parity blocks. -/
theorem prime_or_blocks (px : 0<x) (hh : 2≤h) (fresh : Fresh x t)
    (boundary : run x t=x ∨ x≤2^(h/2)) :
    h ≤ 16*(Nat.log 2 h+2)*(lap 0 x t).card ∨
    ∀ i j, i<j → j<t →
      Factors.block (run x i) h ≠ Factors.block (run x j) h := by
  by_cases high : ∃ i, i<t ∧ 2^h ≤ run x i
  · exact Or.inl (peak_bits px hh boundary high)
  have small (i : ℕ) (hi : i<t) : run x i < 2^h :=
    Nat.lt_of_not_ge fun large => high ⟨i,hi,large⟩
  exact Or.inr fun i j l u => Factors.distinct (small i (by omega)) (small j u) (fresh i j l u)

/-- A fresh cycle either pays the peak prime bound or realizes `t`
different length-`h` parity blocks. `fresh` is the least-period condition. -/
theorem cycle_complexity (px : 0<x) (hh : 2≤h) (fresh : Fresh x t)
    (ret : run x t=x) :
    h ≤ 16*(Nat.log 2 h+2)*(lap 0 x t).card ∨ Factors.Many x h t := by
  rcases prime_or_blocks px hh fresh (Or.inl ret) with bound|inj
  · exact Or.inl bound
  · exact Or.inr ⟨fun i => i,inj⟩

/-- An escaping orbit either pays the peak prime bound or realizes `t`
different length-`h` parity blocks. The start `x` is fixed independently of `t`. -/
theorem escape_complexity (px : 0<x) (hh : 2≤h) (esc : Escapes x)
    (start : x≤2^(h/2)) (t : ℕ) :
    h ≤ 16*(Nat.log 2 h+2)*(lap 0 x t).card ∨ Factors.Many x h t := by
  have fresh : Fresh x t := fun i j l _ => esc i j l
  rcases prime_or_blocks px hh fresh (Or.inr start) with bound|inj
  · exact Or.inl bound
  · exact Or.inr ⟨fun i => i,inj⟩

end Collatz.Moving
