import Mathlib
import Sieve.WavePowers

namespace Collatz.Waves
open Finset

variable {n k m x : ℕ}

private theorem scale_lower (start : x+1=2^k*m) {i : ℕ} (hi : i≤k) :
    3^i*x ≤ 2^i*run x i := by
  have eq : 2^i*(run x i+1) = 3^i*(x+1) := by
    rw [wave_value start hi, start]
    calc
      _ = 2^(i+(k-i))*3^i*m := by rw [pow_add]; ring
      _ = _ := by rw [show i+(k-i)=k by omega]; ring
  rw [mul_add,mul_one,mul_add,mul_one] at eq
  have h : (2:ℕ)^i≤3^i := Nat.pow_le_pow_left (by decide) _
  omega

private theorem scale_square (n : ℕ) :
    (∏ j ∈ range n, (2:ℕ)^(j+1))^2 = (2^n)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_pow,ih,← pow_mul,← pow_mul,← pow_add,← pow_mul]
    rw [show n*(n+1)+(n+1)*2=(n+1)*(n+1+1) by ring]

private theorem scaled_lcm (start : x+1=2^k*m) (hn : n≤k) (p : 0<x) :
    x^(n+1) ≤ (∏ j ∈ range n, (2:ℕ)^(j+1)) * (range (n+1)).lcm (run x) := by
  have a : (∏ j ∈ range n, difference j * x) ≤
      ∏ j ∈ range n, (2:ℕ)^(j+1)*run x (j+1) := by
    apply prod_le_prod
    intro j hj
    have := mem_range.mp hj
    exact (Nat.mul_le_mul_right x (Nat.sub_le _ _)).trans (scale_lower start (by omega))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_range] at a
  let D := ∏ j ∈ range n, difference j
  let F := ∏ j ∈ range n, (2:ℕ)^(j+1)
  let L := (range (n+1)).lcm (run x)
  have pd : 0<D := prod_pos fun _ _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  have pl : 0<L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (run_pos x i p).ne')
  apply Nat.le_of_mul_le_mul_right _ pd
  calc
    _ = D*x^n*x := by rw [pow_succ]; ring
    _ ≤ F*(∏ j ∈ range n, run x (j+1))*x := Nat.mul_le_mul_right x a
    _ = F*(∏ i ∈ range (n+1), run x i) := by rw [prod_range_succ',mul_assoc]; rfl
    _ ≤ F*(L*D) := Nat.mul_le_mul_left F (Nat.le_of_dvd (Nat.mul_pos pl pd) (wave_divides start p hn))
    _ = _ := by rw [mul_assoc]

/-- Count primes in the first k entries, excluding the endpoint. -/
theorem whole_wave_quarter (start : x+1=2^k*m) (hk : 2≤k) :
    k ≤ 4*((range k).biUnion fun i => (run x i).primeFactors).card := by
  let n := k-1
  have en : n+1=k := by unfold n; omega
  have pm : 0 < m := Nat.pos_of_mul_pos_left (show 0<2^k*m by omega)
  have size := Nat.le_mul_of_pos_right (2^k) pm
  have pk : 2^2≤2^k := Nat.pow_le_pow_right (by decide) hk
  have px : 1<x := by omega
  have small : 2^n≤x := by
    have := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (show n<k by omega)
    omega
  have hi (i : ℕ) (l : i≤n) : run x i ≤ x^2 := by
    have h := Moving.value_bound 0 x i
    simp [Moving.value,run] at h
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by decide) l).trans small))
  let r := ((range (n+1)).biUnion fun i => (run x i).primeFactors).card
  have cap : (range (n+1)).lcm (run x) ≤ (x^2)^r :=
    lcm_cap (fun i _ => run_pos x i (by omega)) hi
  have a := scaled_lcm start (show n≤k by omega) (by omega)
  have e : x^((n+1)*2) ≤ x^(n+1+4*r) := by
    rw [pow_mul,pow_add x (n+1)]
    apply (Nat.pow_le_pow_left a 2).trans
    rw [mul_pow,scale_square]
    apply Nat.mul_le_mul (Nat.pow_le_pow_left small _)
    rw [show 4*r=2*r*2 by ring,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left cap _
  have := (Nat.pow_le_pow_iff_right px).mp e
  rw [← en]
  change n+1≤4*r
  omega

end Collatz.Waves
