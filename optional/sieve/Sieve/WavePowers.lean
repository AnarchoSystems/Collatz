import Mathlib
import Collatz.WaveSupport

namespace Collatz.Waves
open Finset

variable {n k m x : ℕ}

private theorem layer_count (s : Finset ℕ) (f : ℕ → ℕ) (E : ℕ) :
    ∑ e ∈ range E, (s.filter fun i => e<f i).card = ∑ i ∈ s, min E (f i) := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  have h : (range E).filter (fun e => e<f i) = range (min E (f i)) := by
    ext e
    simp
  rw [h,card_range]

private theorem charge_first (f g : ℕ → ℕ) (n E : ℕ)
    (bound : ∀ i≤n, f i≤E)
    (gap : ∀ i j, i<j → j≤n → min (f i) (f j) ≤ g (j-i-1)) :
    ∑ i ∈ range (n+1), f i ≤ E + ∑ j ∈ range n, g j := by
  have layer (e : ℕ) : ((range (n+1)).filter fun i => e<f i).card ≤
      1 + ((range n).filter fun j => e<g j).card := by
    let S := (range (n+1)).filter fun i => e<f i
    by_cases h : S.Nonempty
    · let a := S.min' h
      have ha : a ∈ S := S.min'_mem h
      have order (j : ℕ) (hj : j ∈ S.erase a) : a<j :=
        lt_of_le_of_ne (S.min'_le _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have inj : (S.erase a).card ≤ ((range n).filter fun j => e<g j).card := by
        apply card_le_card_of_injOn (fun j => j-a-1)
        · intro j hj
          have l := order j hj
          obtain ⟨b,v⟩ := mem_filter.mp (mem_erase.mp hj).2
          have t := mem_range.mp b
          exact mem_filter.mpr ⟨mem_range.mpr (by change j-a-1<n; omega),
            (lt_min (mem_filter.mp ha).2 v).trans_le (gap a j l (by omega))⟩
        · intro i hi j hj eq
          have := order i hi
          have := order j hj
          change i-a-1=j-a-1 at eq
          omega
      rw [card_erase_of_mem ha] at inj
      change S.card ≤ _
      omega
    · rw [show (range (n+1)).filter (fun i => e<f i) = ∅ from not_nonempty_iff_eq_empty.mp h]
      simp
  have all := sum_le_sum (s:=range E) (fun e _ => layer e)
  rw [sum_add_distrib,layer_count,layer_count,sum_const,card_range,smul_eq_mul,mul_one] at all
  calc
    _ = ∑ i ∈ range (n+1), min E (f i) := by
      exact sum_congr rfl fun i hi => (min_eq_right (bound i
        (Nat.le_of_lt_succ (mem_range.mp hi)))).symm
    _ ≤ _ := all
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum fun _ _ => min_le_right ..) _

/-- One copy of each gap suffices for all excess prime powers.
C may be the least common multiple of the values. -/
theorem gap_product {Y D : ℕ → ℕ} {C : ℕ} (pY : ∀ i≤n, 0<Y i)
    (pD : ∀ j<n, 0<D j) (pC : 0<C) (cover : ∀ i≤n, Y i ∣ C)
    (shared : ∀ i j, i<j → j≤n → (Y i).gcd (Y j) ∣ D (j-i-1)) :
    ∏ i ∈ range (n+1), Y i ∣ C * ∏ j ∈ range n, D j := by
  have y (i : ℕ) (hi : i ∈ range (n+1)) := (pY i (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  have d (j : ℕ) (hj : j ∈ range n) := (pD j (mem_range.mp hj)).ne'
  have nd := prod_ne_zero_iff.mpr d
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr y) (mul_ne_zero pC.ne' nd)).mp
  intro p
  by_cases hp : Nat.Prime p
  · rw [Nat.factorization_mul pC.ne' nd,Finsupp.add_apply,Nat.factorization_prod_apply y,
        Nat.factorization_prod_apply d]
    apply charge_first
    · intro i hi
      exact (Nat.factorization_le_iff_dvd (pY i hi).ne' pC.ne').mpr (cover i hi) p
    · intro i j l b
      apply (hp.pow_dvd_iff_le_factorization (pD (j-i-1) (by omega)).ne').mp
      apply dvd_trans _ (shared i j l b)
      exact Nat.dvd_gcd
        ((hp.pow_dvd_iff_le_factorization (pY i (by omega)).ne').mpr (min_le_left ..))
        ((hp.pow_dvd_iff_le_factorization (pY j b).ne').mpr (min_le_right ..))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

def difference (j : ℕ) := 3^(j+1)-2^(j+1)

theorem wave_divides (start : x+1=2^k*m) (px : 0<x) (hn : n≤k) :
    ∏ i ∈ range (n+1), run x i ∣
      (range (n+1)).lcm (run x) * ∏ j ∈ range n, difference j := by
  apply gap_product (fun i _ => run_pos x i px)
  · intro j _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  · exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (run_pos x i px).ne')
  · intro i hi
    exact dvd_lcm (mem_range.mpr (by omega : i<n+1))
  · intro i j l h
    rw [difference,show j-i-1+1=j-i by omega]
    exact shared_gap start l (by omega) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

/-- The lcm is bounded by the maximum value raised to the number
of distinct primes. -/
theorem lcm_cap {Y : ℕ → ℕ} {M : ℕ} (pY : ∀ i≤n, 0<Y i)
    (bound : ∀ i≤n, Y i≤M) :
    (range (n+1)).lcm Y ≤ M^((range (n+1)).biUnion fun i => (Y i).primeFactors).card := by
  let S := (range (n+1)).biUnion fun i => (Y i).primeFactors
  have non : (range (n+1)).Nonempty := ⟨0,by simp⟩
  choose j hj mx using fun p => exists_max_image _ (fun i => (Y i).factorization p) non
  let f := fun p => p^((Y (j p)).factorization p)
  have div (i : ℕ) (hi : i ∈ range (n+1)) : Y i ∣ ∏ p ∈ S, f p := by
    have e := Nat.prod_primeFactors_pow_factorization (pY i
      (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
    calc
      Y i = _ := e
      _ ∣ ∏ p ∈ (Y i).primeFactors, f p :=
        prod_dvd_prod_of_dvd _ _ fun p _ => Nat.pow_dvd_pow _ (mx p i hi)
      _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (fun p hp => mem_biUnion.mpr ⟨i,hi,hp⟩)
  have h (p : ℕ) := Nat.le_of_lt_succ (mem_range.mp (hj p))
  have pos : 0 < ∏ p ∈ S, f p :=
    prod_pos fun p _ => Nat.pos_of_dvd_of_pos (Nat.ordProj_dvd _ _) (pY _ (h p))
  apply (Nat.le_of_dvd pos (lcm_dvd div)).trans
  rw [← prod_const]
  exact prod_le_prod fun p _ =>
    (Nat.le_of_dvd (pY _ (h p)) (Nat.ordProj_dvd _ p)).trans (bound _ (h p))

private theorem diff_bound (n : ℕ) :
    ∏ j ∈ range n, difference j ≤ 2^(n*(n+1)) := by
  have eq : ∏ j ∈ range n, difference j = gaps n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prod_range_succ,ih,gaps]; rfl
  rw [eq]
  exact gaps_bound n

/-- At least (n+1)/3 distinct primes occur in the initial n steps
when x≥4^n. No upper bound on the cofactor is needed. -/
theorem wave_prime_count (start : x+1=2^k*m) (hn : n≤k)
    (px : 1<x) (large : 4^n≤x) :
    n+1 ≤ 3*((range (n+1)).biUnion fun i => (run x i).primeFactors).card := by
  let r := ((range (n+1)).biUnion fun i => (run x i).primeFactors).card
  have lo (i : ℕ) (hi : i ∈ range (n+1)) : x≤run x i := by
    have le : i≤k := by have := mem_range.mp hi; omega
    apply Nat.le_of_succ_le_succ
    change x+1 ≤ run x i+1
    rw [wave_value start le,start]
    apply Nat.mul_le_mul_right
    calc
      _ = 2^(k-i)*2^i := by rw [← pow_add,Nat.sub_add_cancel le]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have hi (i : ℕ) (l : i≤n) : run x i ≤ 2^n*x := by
    have h := Moving.value_bound 0 x i
    simp [Moving.value,run] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l))
  have p := show 0<x by omega
  have pos : 0 < (range (n+1)).lcm (run x) * ∏ j ∈ range n, difference j := by
    apply Nat.mul_pos
    · exact Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (run_pos x i p).ne')
    · exact prod_pos fun _ _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  have a : x^(n+1) ≤ (2^n*x)^r * 2^(n*(n+1)) := by
    calc
      _ = ∏ _i ∈ range (n+1), x := by rw [prod_const,card_range]
      _ ≤ _ := prod_le_prod lo
      _ ≤ _ := Nat.le_of_dvd pos (wave_divides start p hn)
      _ ≤ _ := Nat.mul_le_mul (lcm_cap (fun i _ => run_pos x i p) hi) (diff_bound n)
  have b : (2^n)^2 ≤ x := by rw [← pow_mul,mul_comm,pow_mul]; exact large
  have f : (2^n*x)^2 ≤ x^3 := by
    rw [mul_pow,show x^3=x*x^2 by ring]
    exact Nat.mul_le_mul_right _ b
  have e : x^((n+1)*2) ≤ x^(3*r+(n+1)) := by
    rw [pow_mul,pow_add x (3*r),pow_mul x 3]
    apply (Nat.pow_le_pow_left a 2).trans
    rw [mul_pow,pow_right_comm (2^n*x) r 2,pow_mul 2 n,pow_right_comm (2^n) (n+1) 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left f _) (Nat.pow_le_pow_left b _)
  have := (Nat.pow_le_pow_iff_right px).mp e
  change n+1≤3*r
  omega

/-- A k-step odd run supplies at least k/6 distinct prime divisors. -/
theorem whole_wave_count (start : x+1=2^k*m) (hk : 2≤k) :
    k ≤ 6*((range (k+1)).biUnion fun i => (run x i).primeFactors).card := by
  let n := (k-1)/2
  have pm : 0 < m := Nat.pos_of_mul_pos_left (show 0<2^k*m by omega)
  have size := Nat.le_mul_of_pos_right (2^k) pm
  have l : 4^n < 2^k := by
    rw [show (4:ℕ)=2^2 by decide,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by unfold n; omega)
  have pk : 2^2≤2^k := Nat.pow_le_pow_right (by decide) hk
  have a := wave_prime_count start (by unfold n; omega : n≤k) (by omega) (by omega)
  have sub : ((range (n+1)).biUnion fun i => (run x i).primeFactors) ⊆
      ((range (k+1)).biUnion fun i => (run x i).primeFactors) := by
    intro p hp
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le
      (by unfold n; omega)),e⟩
  have := card_le_card sub
  have : k≤2*(n+1) := by unfold n; omega
  omega

end Collatz.Waves
