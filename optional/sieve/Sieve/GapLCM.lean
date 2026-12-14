import Sieve.PrimeReuse
import Sieve.WavePowers

namespace Collatz.GapLCM
open Finset

variable {A X : ℕ → ℕ} {n c : ℕ}

/-- The sign is fixed throughout the window. The parameter c is its magnitude. -/
def jumps (A X : ℕ → ℕ) (n c : ℕ) :=
  (∀ i < n, 2^(A i)*X (i+1) = 3*X i+c) ∨
  (∀ i < n, 2^(A i)*X (i+1)+c = 3*X i)

/-- The negative translation gives the same unsigned correction. -/
theorem minus_chain (step : ∀ i < n, 2^(A i)*X (i+1)+c = 3*X i) :
    2^(PrimeReuse.exponent A n)*X n+c*PrimeReuse.correction A n = 3^n*X 0 := by
  induction n with
  | zero => simp [PrimeReuse.exponent,PrimeReuse.correction]
  | succ k ih =>
    have old := ih (fun i hi => step i (by omega))
    have power : PrimeReuse.exponent A (k+1) = PrimeReuse.exponent A k + A k := by
      unfold PrimeReuse.exponent
      rw [sum_range_succ]
    rw [power,pow_add,PrimeReuse.correction_succ]
    calc
      _ = 2^(PrimeReuse.exponent A k)*(2^(A k)*X (k+1)+c)+3*(c*PrimeReuse.correction A k) := by ring
      _ = 3*(2^(PrimeReuse.exponent A k)*X k+c*PrimeReuse.correction A k) := by rw [step k (by omega)]; ring
      _ = _ := by rw [old,pow_succ]; ring

/-- At position i, the inherited part divides the initial phase times 3^i. -/
theorem inherited (step : jumps A X n c) {i : ℕ} (hi : i ≤ n) :
    (X i).gcd c ∣ 3^i*X 0 := by
  have lhs : (X i).gcd c ∣ 2^(PrimeReuse.exponent A i)*X i :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have rhs : (X i).gcd c ∣ c*PrimeReuse.correction A i :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  unfold jumps at step
  rcases step with plus|minus
  · rw [PrimeReuse.chain_identity (A := A) (X := X) (c := c) (k := i)
      (fun j hj => plus j (by omega))] at lhs
    simpa using Nat.dvd_sub lhs rhs
  · rw [← minus_chain (A := A) (X := X) (c := c) (n := i)
      (fun j hj => minus j (by omega))]
    exact Nat.dvd_add lhs rhs

theorem shared (step : jumps A X n c) :
    (X 0).gcd (X n) ∣ c*PrimeReuse.correction A n := by
  unfold jumps at step
  rcases step with plus|minus
  · exact PrimeReuse.chain_reused_dvd plus (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  · have lhs : (X 0).gcd (X n) ∣ 3^n*X 0 :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
    have rhs : (X 0).gcd (X n) ∣ 2^(PrimeReuse.exponent A n)*X n :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _
    rw [← minus_chain minus] at lhs
    simpa using Nat.dvd_sub lhs rhs

/-- Index r represents the positive gap r+1. -/
def block (A : ℕ → ℕ) (n r : ℕ) :=
  (range (n-r)).lcm (fun i => PrimeReuse.correction (fun t => A (i+t)) (r+1))

theorem block_pos (A : ℕ → ℕ) (n r : ℕ) : 0 < block A n r := by
  apply Nat.pos_of_ne_zero
  unfold block
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  change PrimeReuse.correction (fun t => A (i+t)) (r+1) ≠ 0
  rw [PrimeReuse.correction_succ]
  have hp : 0 < (2 : ℕ)^PrimeReuse.exponent (fun t => A (i+t)) r :=
    Nat.pow_pos (by decide)
  omega

/-- D bounds the inherited factor by divisibility for every possible start. -/
theorem charge (step : jumps A X n c) (pos : ∀ i ≤ n, 0 < X i)
    (D : ℕ → ℕ) (pd : ∀ r < n, 0 < D r)
    (cover : ∀ i r, i+r < n → (X i).gcd c ∣ D r) :
    ∏ i ∈ range (n+1), X i ∣
      (range (n+1)).lcm X * ∏ r ∈ range n, D r * block A n r := by
  apply Collatz.Waves.gap_product (Y := X) (D := fun r => D r * block A n r) pos
  · intro r hr
    exact Nat.mul_pos (pd r hr) (block_pos A n r)
  · exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi =>
      (pos i (Nat.le_of_lt_succ (mem_range.mp hi))).ne')
  · intro i hi
    exact Finset.dvd_lcm (mem_range.mpr (by omega : i < n+1))
  · intro i j lt hj
    have piece : jumps (fun t => A (i+t)) (fun t => X (i+t)) (j-i-1+1) c := by
      unfold jumps at step
      rcases step with plus|minus
      · exact Or.inl (fun t ht => plus (i+t) (by omega))
      · exact Or.inr (fun t ht => minus (i+t) (by omega))
    have h := shared piece
    change (X (i+0)).gcd (X (i+(j-i-1+1))) ∣
      c * PrimeReuse.correction (fun t => A (i+t)) (j-i-1+1) at h
    rw [Nat.add_zero,show i+(j-i-1+1) = j by omega] at h
    have hb : PrimeReuse.correction (fun t => A (i+t)) (j-i-1+1) ∣ block A n (j-i-1) := by
      unfold block
      exact Finset.dvd_lcm (mem_range.mpr (by omega : i < n-(j-i-1)))
    apply dvd_trans _ (Nat.mul_dvd_mul (cover i (j-i-1) (by omega)) hb)
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _) h

/-- The longest possible prefix before gap r+1 has length n-r-1. -/
theorem refined (step : jumps A X n c) (pos : ∀ i ≤ n, 0 < X i) (pc : 0 < c) :
    ∏ i ∈ range (n+1), X i ∣ (range (n+1)).lcm X *
      ∏ r ∈ range n, (3^(n-r-1)*X 0).gcd c * block A n r := by
  apply charge step pos (fun r => (3^(n-r-1)*X 0).gcd c)
  · intro r hr
    exact Nat.gcd_pos_of_pos_right _ pc
  · intro i r h
    exact Nat.dvd_gcd ((inherited step (i := i) (by omega)).trans
      (Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (by omega : i ≤ n-r-1)) (dvd_refl _)))
      (Nat.gcd_dvd_right ..)

theorem translated (step : jumps A X n c) (pos : ∀ i ≤ n, 0 < X i) (pc : 0 < c) :
    ∏ i ∈ range (n+1), X i ∣ (range (n+1)).lcm X *
      (c^n * ∏ r ∈ range n, block A n r) := by
  have h := charge step pos (fun _ => c) (fun _ _ => pc)
    (fun i r hi => Nat.gcd_dvd_right (X i) c)
  rw [prod_mul_distrib,prod_const,card_range] at h
  exact h

theorem primitive_window (step : jumps A X n c) (pos : ∀ i ≤ n, 0 < X i)
    (three : c.Coprime 3) (start : c.Coprime (X 0)) :
    ∏ i ∈ range (n+1), X i ∣ (range (n+1)).lcm X *
      ∏ r ∈ range n, block A n r := by
  have unit (i r : ℕ) (hi : i+r < n) : (X i).gcd c ∣ 1 := by
    have cop : c.Coprime (3^i*X 0) := (three.pow_right i).mul_right start
    have div := Nat.dvd_gcd (Nat.gcd_dvd_right (X i) c)
      (inherited step (i := i) (by omega))
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at div
    exact div
  have h := charge step pos (fun _ => 1) (fun _ _ => by decide) unit
  simpa only [one_mul] using h

end Collatz.GapLCM
