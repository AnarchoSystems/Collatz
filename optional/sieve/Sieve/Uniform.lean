import Sieve.Ternary

/-! Explicit time for every arithmetic progression. -/
namespace Collatz.Steer

/-- After consuming the binary prefix, one of two consecutive
progression terms has an odd image. One further step forces a unit mod 3. -/
theorem prefix_unit (x a r : ℕ) (odd : r%2=1) :
    ∃ b ≤ 1, run (x+2^a*r*b) (a+1) % 3 ≠ 0 := by
  obtain ⟨b,hb,h⟩ : ∃ b ≤ 1, run (x+2^a*r*b) a % 2 = 1 := by
    by_cases h : run x a % 2 = 1
    · exact ⟨0,by decide,by simpa using h⟩
    refine ⟨1,by decide,?_⟩
    rw [mul_one,affine,Nat.add_mod,Nat.mul_mod,odd_pow,odd]
    omega
  refine ⟨b,hb,?_⟩
  rw [run_add]
  simp [run,step,h]
  omega

private theorem prefix_height (y t : ℕ) : run y t ≤ 2^t*y := by
  induction t generalizing y with
  | zero => simp [run]
  | succ t ih =>
    rw [run,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ (by unfold step; split <;> omega))

private theorem log_offset (x d : ℕ) :
    Nat.log 2 (x+d) ≤ Nat.log 2 x + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases h : x+d = 0
    · rw [← add_assoc,h]; simp
    rw [← add_assoc]
    have := Nat.log_mono_right (b := 2) (by omega : x+d+1 ≤ (x+d)*2)
    rw [Nat.log_mul_base (by decide) h] at this
    omega

theorem prefix_log {x d b t : ℕ} (hb : b ≤ 1) :
    Nat.log 2 (run (x+d*b) t) ≤ Nat.log 2 x + d + t := by
  have cap := (prefix_height (x+d*b) t).trans
    (Nat.mul_le_mul_left (2^t) (Nat.add_le_add_left (Nat.mul_le_mul_left d hb) x))
  rw [mul_one] at cap
  refine (Nat.log_mono_right cap).trans ?_
  by_cases h : x+d=0
  · rw [h]; simp
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<2) (x+d))
    (show 0<2^t by positivity)
  rw [← pow_add] at lt
  have := Nat.log_lt_of_lt_pow (by positivity) lt
  have := log_offset x d
  omega

def uniformBound (d x : ℕ) := 48*d^2 + Nat.log 2 x

/-- Absorb ternary growth during the prefix into the square of the
original modulus, using 3^a ≤ (2^a)^2. -/
theorem prefix_cost {a q k x b : ℕ} (pq : 0<q) (hb : b≤1) :
    let d := 2^a*(q*3^k)
    let y := x+d*b
    a+1 + ternaryBound q (k+odds y (a+1)) (run y (a+1)) ≤ uniformBound d x := by
  intro d y
  have pqk : 0<q*3^k := by positivity
  have pd : 0<d := by unfold d; positivity
  have ad : a+1 ≤ d := Nat.le_trans Nat.lt_two_pow_self (Nat.le_mul_of_pos_right _ pqk)
  have qd : q ≤ d := (Nat.le_mul_of_pos_right q (by positivity : 0<3^k)).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
  have small : q*3^k*3^a ≤ d^2 := by
    calc
      _ ≤ (q*3^k)^2 * 4^a := Nat.mul_le_mul (by nlinarith)
        (Nat.pow_le_pow_left (by decide) _)
      _ = d^2 := by
        unfold d
        rw [mul_pow (2^a),mul_comm,← pow_mul,mul_comm a,pow_mul]
        norm_num
  have cost : (4*q+1)*3^(k+odds y (a+1)) ≤ 15*d^2 := by
    calc
      _ ≤ (5*q)*3^(k+(a+1)) := Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (odds_le y _) k))
      _ = 15*(q*3^k*3^a) := by rw [pow_add,pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have lo : Nat.log 2 (run y (a+1)) ≤ Nat.log 2 x + d + (a+1) := prefix_log hb
  unfold ternaryBound uniformBound
  nlinarith [Nat.mul_le_mul qd qd]

theorem uniform_time_all (x d : ℕ) (hd : 0<d) (m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ uniformBound d x ∧ run (x+d*j) t=m := by
  obtain ⟨a,r,odd,rfl⟩ := strip d hd
  obtain ⟨k,q,unit,rfl⟩ := Progressions.strip3 r (by omega)
  have qo : q%2=1 := by rw [Nat.mul_mod,odd_pow] at odd; omega
  have pq : 0<q := by omega
  have : NeZero q := ⟨pq.ne'⟩
  let d := 2^a*(q*3^k)
  obtain ⟨b,hb,h⟩ := prefix_unit x a _ odd
  let y := x+d*b
  obtain ⟨j,t,ht,hit⟩ := uniform_time_ternary (Progressions.unit2 qo).symm
    (Progressions.unit3 unit).symm (k+odds y (a+1)) _ m h hm
  refine ⟨b+2*j,a+1+t,(Nat.add_le_add_left ht _).trans (prefix_cost pq hb),?_⟩
  rw [show x+2^a*(q*3^k)*(b+2*j) = y+2^(a+1)*(q*3^k*j) by unfold y d; ring,
    run_add,affine]
  rw [pow_add] at hit
  rw [show 3^odds y (a+1)*(q*3^k*j) = q*(3^k*3^odds y (a+1))*j by ring]
  exact hit

/-- Every inverse step at most doubles the current value. -/
theorem ancestor_height (y t : ℕ) : y ≤ 2^t*run y t := by
  induction t generalizing y with
  | zero => simp [run]
  | succ t ih =>
    rw [run,pow_succ',mul_assoc]
    exact (show y ≤ 2*step y by unfold step; split <;> omega).trans
      (Nat.mul_le_mul_left 2 (ih _))

theorem uniform_height (x d : ℕ) (hd : 0<d) (m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ uniformBound d x ∧ run (x+d*j) t=m ∧
      x+d*j ≤ 2^(48*d^2) * max x 1 * m := by
  obtain ⟨j,t,ht,h⟩ := uniform_time_all x d hd m hm
  refine ⟨j,t,ht,h,?_⟩
  have cap := ancestor_height (x+d*j) t
  rw [h] at cap
  have lo : 2^Nat.log 2 x ≤ max x 1 := by
    by_cases zero : x=0
    · simp [zero]
    exact (Nat.pow_log_le_self 2 zero).trans (le_max_left _ _)
  apply cap.trans
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_right (by decide : 0<2) ht).trans
  rw [uniformBound,pow_add]
  exact Nat.mul_le_mul_left _ lo

/-- For target one, even the best choice of j needs the logarithmic
term. Our time bound is within an additive constant depending on d. -/
theorem time_lower_one {x d j t : ℕ} (h : run (x+d*j) t=1) :
    Nat.log 2 x ≤ t := by
  have cap := ancestor_height (x+d*j) t
  rw [h,mul_one] at cap
  have l := Nat.log_mono_right (b := 2) ((Nat.le_add_right x (d*j)).trans cap)
  simpa using l

end Collatz.Steer
