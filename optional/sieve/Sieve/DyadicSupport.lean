import Sieve.PrivatePowers

/-! A dyadic product bound for all repeated prime powers. -/
namespace Collatz.Moving
open Finset

variable {c x k N : ℕ}

/-- At each split retain the larger of the two representatives.
The smaller costs at most 3 to the power of the interval length. -/
theorem dyadic_product (f : ℕ → ℕ)
    (gap : ∀ i j, i<j → min (f i) (f j) ≤ 3^(j-i)) (a k : ℕ) :
    ∃ i, a ≤ i ∧ i < a+2^k ∧
      ∏ t ∈ range (2^k), f (a+t) ≤ 3^(k*2^k)*f i := by
  induction k generalizing a with
  | zero => exact ⟨a,by omega,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨i,ai,bi,u⟩ := ih a
    obtain ⟨j,aj,bj,v⟩ := ih (a+2^k)
    have h := (gap i j (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by omega : j-i ≤ 2^k+2^k))
    let l := if f i≤f j then j else i
    have e : f i*f j = min (f i) (f j)*f l := by
      unfold l
      split
      · rw [min_eq_left (by omega)]
      · rw [min_eq_right (by omega),mul_comm]
    rw [pow_succ, Nat.mul_two,prod_range_add]
    refine ⟨l,by unfold l; split <;> omega,by unfold l; split <;> omega,?_⟩
    simp only [← Nat.add_assoc] at *
    calc
      _ ≤ _ := Nat.mul_le_mul u v
      _ = 3^(k*2^k)*3^(k*2^k)*(f i*f j) := by ring
      _ ≤ 3^(k*2^k)*3^(k*2^k)*(3^(2^k+2^k)*f l) := by
        rw [e]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = _ := by
        rw [← mul_assoc,← pow_add,← pow_add]
        congr 2
        ring

def part (c x p i : ℕ) :=
  if 0<kick c x i then p^((value c x i).factorization p) else 1

private theorem part_gap (px : 0<x) (hc : c≤1) (p i j : ℕ) (lt : i<j) :
    min (part c x p i) (part c x p j) ≤ 3^(j-i) := by
  unfold part
  split
  · rename_i hi
    split
    · apply le_trans _ (window_gcd lt hi hc)
      have a := Nat.ordProj_dvd (value c x i) p
      have b := Nat.ordProj_dvd (value c x j) p
      rcases le_total ((value c x i).factorization p) ((value c x j).factorization p) with l|l
      · exact le_trans (min_le_left _ _) (Nat.le_of_dvd
          (Nat.gcd_pos_of_pos_left _ (value_pos c px i))
          (Nat.dvd_gcd a ((Nat.pow_dvd_pow _ l).trans b)))
      · exact le_trans (min_le_right _ _) (Nat.le_of_dvd
          (Nat.gcd_pos_of_pos_left _ (value_pos c px i))
          (Nat.dvd_gcd ((Nat.pow_dvd_pow _ l).trans a) b))
    · exact (min_le_right ..).trans (Nat.pow_pos (by decide))
  · exact (min_le_left ..).trans (Nat.pow_pos (by decide))

private theorem part_product (px : 0<x) (hc : c≤1) (p k : ℕ) :
    ∏ i ∈ range (2^k), part c x p i ≤ 3^(k*2^k)*(2^(2^k)*value c x 0) := by
  obtain ⟨i,_,hi,h⟩ := dyadic_product _ (part_gap (x:=x) px hc p) 0 k
  simp only [zero_add] at h hi
  apply h.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ ((value_bound c x i).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hi.le)))
  unfold part
  split
  · exact Nat.le_of_dvd (value_pos c px i) (Nat.ordProj_dvd _ _)
  · exact value_pos c px i

def slots (c x n : ℕ) := (range n).filter (fun i => 0<kick c x i)

theorem volume (px : 0<x) (hc : c≤1) (S : Finset ℕ) (ps : ∀ p ∈ S, Nat.Prime p)
    (cover : ∀ i<2^k, (value c x i).primeFactors ⊆ S) :
    ∏ i ∈ slots c x (2^k), value c x i ≤
      (3^(k*2^k)*(2^(2^k)*value c x 0))^S.card := by
  have one (i : ℕ) (hi : i ∈ range (2^k)) :
      (if 0<kick c x i then value c x i else 1) = ∏ p ∈ S, part c x p i := by
    by_cases h : 0<kick c x i
    · simp only [part,ite_eq_left h]
      calc
        _ = ∏ p ∈ (value c x i).primeFactors, p^((value c x i).factorization p) :=
          Nat.prod_primeFactors_pow_factorization (value_pos c px i).ne'
        _ = _ := by
          apply prod_subset (cover i (mem_range.mp hi))
          intro p hp ne
          have d : ¬p ∣ value c x i :=
            fun dv => ne (Nat.mem_primeFactors.mpr ⟨ps p hp,dv,(value_pos c px i).ne'⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd d,pow_zero]
    · simp [part,h]
  rw [slots,prod_filter,prod_congr rfl one,prod_comm,← prod_const]
  exact prod_le_prod fun p _ => part_product px hc p k

theorem volume_lower (x : ℕ) (c n : ℕ) (high : 4^n≤value c x 0) :
    value c x 0 ^ (slots c x n).card ≤ (∏ i ∈ slots c x n, value c x i)^2 := by
  rw [← prod_const,← prod_pow]
  apply prod_le_prod
  intro i hi
  have l := mem_range.mp (mem_filter.mp hi).1
  have low : value c x 0 ≤ 2^i*value c x i := by
    rw [affine]
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds x i))).trans
      (Nat.le_add_right ..)
  have f : 2^i ≤ value c x i := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    rw [← pow_two,← pow_mul,Nat.mul_comm i, pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2^2) l.le).trans (high.trans low)
  exact low.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ f)

/-- In windows of length 2^k the cost per prime is at most 2d+4
selected slots when the starting height absorbs the dyadic loss
to exponent d. No abc input is used. -/
theorem dyadic_count {t d : ℕ} (px : 0<x) (hc : c≤1)
    (period : 0<t ∧ run x t=x ∨ 2^k≤t)
    (high : 4^(2^k)≤value c x 0) (loss : 3^(k*2^k)≤value c x 0 ^ d) :
    (slots c x (2^k)).card ≤ (d+2)*2*(lap c x t).card := by
  have ps : ∀ p ∈ lap c x t, Nat.Prime p := by
    intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp a).1
  have cov : ∀ i<2^k, (value c x i).primeFactors ⊆ lap c x t := by
    intro i hi p hp
    apply mem_biUnion.mpr
    rcases period with ⟨pt,cyc⟩|len
    · have eq : run x i = run x (i%t) := by
        conv => lhs; arg 2; rw [← Nat.mod_add_div i t,Nat.add_comm]
        rw [run_add,run_cycle x t _ cyc]
      refine ⟨i%t,mem_range.mpr (Nat.mod_lt i pt),?_⟩
      unfold value at hp ⊢
      rwa [eq] at hp
    · exact ⟨i,mem_range.mpr (by omega),hp⟩
  have gt : 1<value c x 0 := (Nat.one_lt_pow (by positivity) (by decide : 1<4)).trans_le high
  have f : 2^(2^k) ≤ value c x 0 :=
    (Nat.pow_le_pow_left (by decide : 2≤4) _).trans high
  have b : 3^(k*2^k)*(2^(2^k)*value c x 0) ≤ value c x 0 ^ (d+2) := by
    rw [pow_add,pow_two]
    exact Nat.mul_le_mul loss (Nat.mul_le_mul_right _ f)
  apply (Nat.pow_le_pow_iff_right gt).mp
  apply (volume_lower x c _ high).trans
  apply (Nat.pow_le_pow_left (volume px hc _ ps cov) 2).trans
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left b _) _).trans
  rw [← pow_mul,← pow_mul,show (d+2)*((lap c x t).card*2)=(d+2)*2*(lap c x t).card by ring]

theorem dyadic_minimum {t : ℕ} (period : 0<t ∧ run x t=x ∨ 2^k≤t)
    (high : 4^(2^k)≤x) (minimum : x≤run x (2^k)) :
    2^k ≤ 4*(k+2)*(lap 0 x t).card := by
  have px := Nat.lt_of_lt_of_le (by positivity) high
  have a : 4^(2^k)≤value 0 x 0 := by simpa [value,run]
  have b : 3^(k*2^k)≤value 0 x 0 ^ k := by
    rw [Nat.mul_comm k,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (by decide : 3≤4) _).trans a) _
  have bound := dyadic_count px (by decide : 0≤1) period a b
  rw [slots,odd_card] at bound
  have l : 2^k ≤ 2*odds x (2^k) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ minimum).trans
      (cost_steps px _)) px
  exact l.trans ((Nat.mul_le_mul_left 2 bound).trans (by apply le_of_eq; ring))

/-- For every fixed dyadic length, some arbitrarily late windows have
at least one prime per twelve positions in aggregate. -/
theorem dyadic_escape (esc : Escapes x) (k L : ℕ) :
    ∃ t≥L, 2^k ≤ 12*(lap 0 (run x t) (2^k)).card := by
  classical
  obtain ⟨T,ht⟩ := esc.eventually (4^(2^k)+3^(k*2^k))
  have ex : ∃ y, ∃ t≥max T L, run x t=y := ⟨_,max T L,le_rfl,rfl⟩
  obtain ⟨t,lt,e⟩ := Nat.find_spec ex
  have high := ht t (by omega)
  have minimum : run x t ≤ run (run x t) (2^k) := by
    rw [← run_add,e]
    exact Nat.find_min' ex ⟨t+2^k,lt.trans (Nat.le_add_right ..),rfl⟩
  have a : 4^(2^k) ≤ value 0 (run x t) 0 := by simpa [value,run] using (Nat.le_trans (Nat.le_add_right ..) high)
  have b : 3^(k*2^k) ≤ value 0 (run x t) 0 ^ 1 := by simpa [value,run] using (Nat.le_trans (Nat.le_add_left ..) high)
  have px : 0<run x t := (by positivity : 0<4^(2^k)+3^(k*2^k)).trans_le high
  have bound := dyadic_count px (by decide : 0≤1) (Or.inr le_rfl) a b
  rw [slots,odd_card] at bound
  have l : 2^k ≤ 2*odds (run x t) (2^k) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ minimum).trans
      (cost_steps px _)) px
  exact ⟨t,by omega,by omega⟩

end Collatz.Moving
