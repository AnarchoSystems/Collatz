import Mathlib

/- Exact prime-reuse constraints between odd phases. -/
namespace Collatz.PrimeReuse
open Finset

variable {a b c x y z p : ℕ}

/-- Total power of two removed by the first `k` odd jumps. -/
def exponent (A : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range k, A i

/-- The unsigned additive correction accumulated by a chain of odd jumps. -/
def correction (A : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range k, 3^(k-1-i)*2^(exponent A i)

/-- Appending one jump multiplies the old correction by three and adds
the accumulated power of two. -/
theorem correction_succ (A : ℕ → ℕ) (k : ℕ) :
    correction A (k+1) = 3*correction A k+2^(exponent A k) := by
  rw [correction, sum_range_succ, correction]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have ik : i<k := mem_range.mp hi
  rw [show k-i=(k-1-i)+1 by omega,pow_succ]
  ring

/-- Consecutive odd phases for the `3x+c` map can only share primes
coming from the translation. -/
theorem jump_gcd_dvd (eq : 2^a*y = 3*x+c) : x.gcd y ∣ c := by
  have dy : x.gcd y ∣ 2^a*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) _
  have dx : x.gcd y ∣ 3*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) _
  rw [eq] at dy
  have sub := Nat.dvd_sub dy dx
  simpa using sub

/-- For an odd phase, the common factor is exactly the part inherited from `c`. -/
theorem jump_gcd_eq (odd : Odd x) (eq : 2^a*y = 3*x+c) :
    x.gcd y = x.gcd c := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left x y) (jump_gcd_dvd eq)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left x c)
    have sum : x.gcd c ∣ 3*x+c := Nat.dvd_add
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x c) _) (Nat.gcd_dvd_right x c)
    rw [← eq] at sum
    have cop : (x.gcd c).Coprime (2^a) :=
      (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left x c)
        (Nat.coprime_two_right.mpr odd)).pow_right _
    exact cop.dvd_of_dvd_mul_left sum

/-- Consecutive odd phases of the ordinary map are coprime. -/
theorem jump_coprime (eq : 2^a*y = 3*x+1) : x.Coprime y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.eq_one_of_dvd_one (jump_gcd_dvd eq)

/-- Two consecutive non-unit odd phases require two different primes. -/
theorem jump_distinct_primes (hx : 1<x) (hy : 1<y) (eq : 2^a*y = 3*x+1) :
    ∃ p q, p.Prime ∧ q.Prime ∧ p ∣ x ∧ q ∣ y ∧ p≠q := by
  obtain ⟨p,pp,px⟩ := Nat.exists_prime_and_dvd (by omega : x≠1)
  obtain ⟨q,pq,qy⟩ := Nat.exists_prime_and_dvd (by omega : y≠1)
  refine ⟨p,q,pp,pq,px,qy,?_⟩
  intro same
  have py : p ∣ y := same ▸ qy
  have pg : p ∣ x.gcd y := Nat.dvd_gcd px py
  have one : x.gcd y=1 := Nat.coprime_iff_gcd_eq_one.mp (jump_coprime eq)
  rw [one] at pg
  exact pp.ne_one (Nat.eq_one_of_dvd_one pg)

/-- A positive return containing only one odd phase is the `1 → 4 → 2 → 1` lap. -/
theorem one_odd_return (_px : 0<x) (eq : 2^a*x = 3*x+1) : x=1 ∧ a=2 := by
  have pow : 3≤2^a := by
    by_cases small : 2^a≤2
    · have mul := Nat.mul_le_mul_right x small
      omega
    · omega
  have fac : (2^a-3)*x=1 := by
    rw [Nat.sub_mul]
    omega
  have xd : x ∣ 1 := ⟨2^a-3,by rw [mul_comm,fac]⟩
  have xone := Nat.eq_one_of_dvd_one xd
  have epow : 2^a=2^2 := by rw [xone] at eq; simpa using eq
  exact ⟨xone,Nat.pow_right_injective (by decide) epow⟩

/-- Eliminating the middle odd phase retains the exact correction. -/
theorem two_jump (first : 2^a*y = 3*x+c) (second : 2^b*z = 3*y+c) :
    2^(a+b)*z = 9*x+c*(2^a+3) := by
  calc
    _ = 2^a*(2^b*z) := by rw [pow_add]; ring
    _ = 2^a*(3*y+c) := by rw [second]
    _ = 3*(2^a*y)+2^a*c := by ring
    _ = 3*(3*x+c)+2^a*c := by rw [first]
    _ = _ := by ring

/-- A prime reused after two odd phases divides the two-jump correction. -/
theorem reused_dvd (first : 2^a*y = 3*x+c) (second : 2^b*z = 3*y+c)
    (px : p ∣ x) (pz : p ∣ z) : p ∣ c*(2^a+3) := by
  have left : p ∣ 2^(a+b)*z := dvd_mul_of_dvd_right pz _
  have right : p ∣ 9*x := dvd_mul_of_dvd_right px _
  rw [two_jump first second] at left
  have sub := Nat.dvd_sub left right
  simpa using sub

/-- For `3x+1`, every prime reused two odd phases later divides `2^a+3`. -/
theorem reused_dvd_one (first : 2^a*y = 3*x+1) (second : 2^b*z = 3*y+1)
    (px : p ∣ x) (pz : p ∣ z) : p ∣ 2^a+3 := by
  simpa using reused_dvd first second px pz

/-- Exact affine identity for an arbitrary finite chain of odd phases. -/
theorem chain_identity {A X : ℕ → ℕ} {k : ℕ}
    (step : ∀ i<k, 2^(A i)*X (i+1) = 3*X i+c) :
    2^(exponent A k)*X k = 3^k*X 0+c*correction A k := by
  induction k with
  | zero => simp [exponent,correction]
  | succ k ih =>
    have old := ih (fun i hi => step i (by omega))
    rw [exponent, sum_range_succ, pow_add, Nat.mul_assoc, step k (by omega)]
    change 2^(exponent A k)*(3*X k+c) = _
    calc
      _ = 3*(2^(exponent A k)*X k)+c*2^(exponent A k) := by ring
      _ = 3*(3^k*X 0+c*correction A k)+c*2^(exponent A k) := by rw [old]
      _ = _ := by rw [correction_succ,pow_succ]; ring

/-- Any prime reused at the endpoints of an odd-phase chain divides its correction. -/
theorem chain_reused_dvd {A X : ℕ → ℕ} {k : ℕ}
    (step : ∀ i<k, 2^(A i)*X (i+1) = 3*X i+c)
    (first : p ∣ X 0) (last : p ∣ X k) : p ∣ c*correction A k := by
  have left : p ∣ 2^(exponent A k)*X k := dvd_mul_of_dvd_right last _
  have right : p ∣ 3^k*X 0 := dvd_mul_of_dvd_right first _
  rw [chain_identity step] at left
  have sub := Nat.dvd_sub left right
  simpa using sub

/-- Consecutive odd phases of the mirror map are also coprime. -/
theorem mirror_jump_coprime (eq : 2^a*y+1 = 3*x) : x.Coprime y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have dy : x.gcd y ∣ 2^a*y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) _
  have dx : x.gcd y ∣ 3*x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) _
  rw [← eq] at dx
  have sub := Nat.dvd_sub dx dy
  exact Nat.eq_one_of_dvd_one (by simpa using sub)

/-- Two mirror jumps have the same unsigned correction as two ordinary jumps. -/
theorem mirror_two_jump (first : 2^a*y+1 = 3*x) (second : 2^b*z+1 = 3*y) :
    2^(a+b)*z+(2^a+3) = 9*x := by
  calc
    _ = 2^a*(2^b*z+1)+3 := by rw [pow_add]; ring
    _ = 2^a*(3*y)+3 := by rw [second]
    _ = 3*(2^a*y+1) := by ring
    _ = 3*(3*x) := by rw [first]
    _ = _ := by ring

/-- The mirror has the same unsigned two-jump prime-reuse constraint. -/
theorem mirror_reused_dvd (first : 2^a*y+1 = 3*x) (second : 2^b*z+1 = 3*y)
    (px : p ∣ x) (pz : p ∣ z) : p ∣ 2^a+3 := by
  have left : p ∣ 2^(a+b)*z := dvd_mul_of_dvd_right pz _
  have right : p ∣ 9*x := dvd_mul_of_dvd_right px _
  rw [← mirror_two_jump first second] at right
  have sub := Nat.dvd_sub right left
  simpa using sub

/-- The translation `+5` has a nontrivial one-odd-phase return and shared factor `5`. -/
theorem five_control : 2^2*5 = 3*5+5 ∧ Nat.gcd 5 5=5 := by decide

end Collatz.PrimeReuse
