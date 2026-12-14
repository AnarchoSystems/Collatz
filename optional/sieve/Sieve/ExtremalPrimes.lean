import Mathlib
import Sieve.PrimeReuse

namespace Collatz.ExtremalPrimes
open Finset
open PrimeReuse

variable {a b m n E p q u v x y z : ℕ}

/-- The elementary product bound used for an extremal cycle already
forces the average odd-phase exponent below two. -/
theorem exponent_lt_twice (hm : 0 < m) (bound : 5^m*2^E ≤ 16^m) : E < 2*m := by
  by_cases small : E < 2*m
  · exact small
  have two : 2^(2*m) ≤ 2^E := Nat.pow_le_pow_right (by decide) (by omega)
  have lower : 20^m ≤ 5^m*2^E := by
    rw [show (20:ℕ)=5*4 by decide,mul_pow,show (4:ℕ)=2^2 by decide,← pow_mul]
    exact Nat.mul_le_mul_left _ two
  have bad : 20^m ≤ 16^m := lower.trans bound
  have strict : 16^m < 20^m := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-- Positive exponents with average below two include a unit exponent. -/
theorem some_unit_exponent (hm : 0 < m) (A : ℕ → ℕ)
    (pos : ∀ i < m, 0 < A i) (small : ∑ i ∈ range m, A i < 2*m) :
    ∃ i, i < m ∧ A i = 1 := by
  by_cases found : ∃ i, i < m ∧ A i = 1
  · exact found
  have two (i : ℕ) (hi : i ∈ range m) : 2 ≤ A i := by
    have positive := pos i (mem_range.mp hi)
    have ne : A i ≠ 1 := by
      intro one
      exact found ⟨i,mem_range.mp hi,one⟩
    omega
  have lower : ∑ i ∈ range m, 2 ≤ ∑ i ∈ range m, A i :=
    sum_le_sum fun i hi => two i hi
  have sumTwo : ∑ _i ∈ range m, 2 = 2*m := by simp [mul_comm]
  rw [sumTwo] at lower
  omega

/-- If the source prime is reused two odd phases later, a unit first
exponent forces that prime to be five. -/
theorem unit_source_five (pp : p.Prime)
    (first : 2^a*y = 3*x+1) (second : 2^b*z = 3*y+1)
    (px : p ∣ x) (pz : p ∣ z) (unit : a = 1) : p = 5 := by
  have d := reused_dvd_one first second px pz
  rw [unit] at d
  have p5 : p ∣ 5 := by simpa using d
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp p5 with one|five
  · exact (pp.ne_one one).elim
  · exact five

/-- Reusing powers of five retains the whole common power, not merely
the underlying prime. -/
theorem five_power_reuse (first : 2^a*y = 3*x+1)
    (second : 2^b*z = 3*y+1) (ux : 5^u ∣ x) (vz : 5^v ∣ z) :
    5^(min u v) ∣ 2^a+3 := by
  apply reused_dvd_one first second
  · exact (Nat.pow_dvd_pow 5 (min_le_left u v)).trans ux
  · exact (Nat.pow_dvd_pow 5 (min_le_right u v)).trans vz

/-- Reusing two nontrivial powers of five rules out exponents one and two. -/
theorem exponent_three_of_five_reuse (hu : 2 ≤ u) (hv : 2 ≤ v)
    (reuse : 5^(min u v) ∣ 2^a+3) : 3 ≤ a := by
  have d : 5^2 ∣ 2^a+3 :=
    (Nat.pow_dvd_pow 5 (le_min hu hv)).trans reuse
  have lower : 25 ≤ 2^a+3 := by
    exact Nat.le_of_dvd (Nat.add_pos_right _ (by decide : 0 < 3)) d
  by_cases large : 3 ≤ a
  · exact large
  have pow : 2^a≤2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have pow' : 2^a≤4 := by simpa using pow
  omega

/-- In alternating five/q data with the cycle exponent budget, at least
one phase supported on five is exactly five.  The cyclic bookkeeping that
supplies `reuse` and `budget` is kept explicit in the hypotheses. -/
theorem some_five_phase (hn : 0 < n) (A B U nextIndex : ℕ → ℕ)
    (pa : ∀ i < n, 0 < A i) (pb : ∀ i < n, 0 < B i)
    (pu : ∀ i < n, 0 < U i) (next_lt : ∀ i < n, nextIndex i < n)
    (reuse : ∀ i < n, 5^(min (U i) (U (nextIndex i))) ∣ 2^(A i)+3)
    (budget : (∑ i ∈ range n, A i)+(∑ i ∈ range n, B i) < 4*n) :
    ∃ i, i < n ∧ U i = 1 := by
  by_cases found : ∃ i, i < n ∧ U i = 1
  · exact found
  have up (i : ℕ) (hi : i < n) : 2 ≤ U i := by
    have positive := pu i hi
    have ne : U i ≠ 1 := by
      intro one
      exact found ⟨i,hi,one⟩
    omega
  have ap (i : ℕ) (hi : i < n) : 3 ≤ A i := by
    apply exponent_three_of_five_reuse (up i hi) (up (nextIndex i) (next_lt i hi))
    exact reuse i hi
  have asum : 3*n ≤ ∑ i ∈ range n, A i := by
    calc
      _ = ∑ _i ∈ range n, 3 := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => ap i (mem_range.mp hi)
  have bsum : n ≤ ∑ i ∈ range n, B i := by
    calc
      _ = ∑ _i ∈ range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => pb i (mem_range.mp hi)
  omega

/-- The ordinary odd successor of five cannot be a positive power of
an odd prime at least five: its numerator is sixteen. -/
theorem no_large_prime_after_five (pq : q.Prime) (hq : 5 ≤ q) (hv : 0 < v)
    (eq : 2^a*q^v = 3*5+1) : False := by
  have qpow : q ∣ q^v := by
    simpa using Nat.pow_dvd_pow q (show 1≤v by omega)
  have left : q ∣ 2^a*q^v := dvd_mul_of_dvd_right qpow _
  rw [eq] at left
  have qtwo : q ∣ 2 := pq.dvd_of_dvd_pow (show q ∣ 2^4 by simpa using left)
  have small := Nat.le_of_dvd (by decide : 0 < 2) qtwo
  omega

/-- No alternating two-prime cycle data can satisfy the ordinary step
equations, the exact reuse divisibility and the cycle exponent budget.
The hypotheses isolate the finite bookkeeping supplied by a hypothetical
extremal cycle. -/
theorem no_extremal_data (hn : 0 < n) (pq : q.Prime) (hq : 5 ≤ q)
    (A B U V nextIndex : ℕ → ℕ)
    (pa : ∀ i < n, 0 < A i) (pb : ∀ i < n, 0 < B i)
    (pu : ∀ i < n, 0 < U i) (pv : ∀ i < n, 0 < V i)
    (next_lt : ∀ i < n, nextIndex i < n)
    (reuse : ∀ i < n, 5^(min (U i) (U (nextIndex i))) ∣ 2^(A i)+3)
    (budget : (∑ i ∈ range n, A i)+(∑ i ∈ range n, B i) < 4*n)
    (step : ∀ i < n, 2^(A i)*q^(V i) = 3*5^(U i)+1) : False := by
  obtain ⟨i,hi,one⟩ := some_five_phase hn A B U nextIndex pa pb pu next_lt reuse budget
  apply no_large_prime_after_five pq hq (pv i hi)
  have eq := step i hi
  rw [one] at eq
  simpa using eq

end Collatz.ExtremalPrimes
