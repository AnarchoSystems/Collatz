import Sieve.Mixed
import Collatz.Progressions

/-! Steering in unit classes modulo powers of three. -/
namespace Collatz.Steer

variable {q i n : ℕ}

/-- A lift digit can be taken from the multiples of n when 3 ∤ n. -/
private theorem raise_one (hn : n%3 ≠ 0) {z : ℕ} (h : (z+1)%3^(i+1)=0) :
    ∃ s ≤ 2, (4^(3^i*n*s)*z+1)%3^(i+2)=0 := by
  obtain ⟨r,hr,l⟩ := lift i z h
  obtain ⟨s,hs,e⟩ : ∃ s ≤ 2, n*s%3=r := by
    rcases (show n%3=1 ∨ n%3=2 by omega) with a|a
    · exact ⟨r,by omega,by rw [Nat.mul_mod,a,one_mul]; omega⟩
    · exact ⟨(3-r)%3,by omega,by rw [Nat.mul_mod,a]; omega⟩
  refine ⟨s,hs,?_⟩
  rw [show 3^i*n*s = 3^i*r+3^(i+1)*(n*s/3) by
    rw [mul_assoc,pow_succ,mul_assoc,← mul_add,← e,Nat.mod_add_div]]
  exact shift _ _ _ _ l

/-- Raising k digits leaves the residue modulo q unchanged. -/
theorem raise_ready (period : ((4 : ZMod q)^(3^i))^n=1) (hn : n%3 ≠ 0)
    {z : ℕ} (h : (z+1)%3^(i+1)=0) (k : ℕ) :
    ∃ e ≤ 3^i*n*3^k, (4^e : ZMod q)=1 ∧ (4^e*z+1)%3^(i+k+1)=0 := by
  induction k with
  | zero => exact ⟨0,by omega,by simp,by simpa using h⟩
  | succ k ih =>
    obtain ⟨e,he,eq,ready⟩ := ih
    obtain ⟨s,hs,a⟩ := raise_one hn ready
    refine ⟨3^(i+k)*n*s+e,?_,?_,?_⟩
    · rw [show 3^(i+k)*n*s=3^i*n*3^k*s by rw [pow_add]; ring,
        pow_succ 3 k,← mul_assoc]
      have := Nat.mul_le_mul_left (3^i*n*3^k) hs
      omega
    · rw [pow_add,eq,mul_one,show 3^(i+k)*n*s=3^i*n*(3^k*s) by rw [pow_add]; ring,
        pow_mul,pow_mul _ (3^i),period,one_pow]
    · rw [pow_add,mul_assoc]
      exact a

private theorem run_double (z a : ℕ) : run (2^a*z) a = z := by
  induction a with
  | zero => simp [run]
  | succ a ih =>
    rw [pow_succ',mul_assoc,run]
    have eq (w : ℕ) : step (2*w)=w := by unfold step; split <;> omega
    rw [eq,ih]

/-- Prescribe the final doublings before choosing the q-residue.
The exponent includes enough doublings to clear the starting offset. -/
theorem turn_unit (k x : ℕ) (hx : x%3 ≠ 0) :
    ∃ a ≤ Nat.log 2 x + 3^k, x < 2^a ∧
      ∀ w : ℕ, 3^k ∣ w+1 → 2^a*w ≡ x [MOD 3^k] := by
  let L := Nat.log 2 x + 1
  let u := 3^(k+1)-1
  have pos : 0 < 3^(k+1) := by positivity
  have up : u+1=3^(k+1) := Nat.sub_add_cancel pos
  have um : u%3=2 := by rw [pow_succ] at up; omega
  have nz : 2^L*u%3 ≠ 0 := by
    have := Progressions.pow_unit L
    rw [Nat.mul_mod,um]; omega
  obtain ⟨j,h⟩ := Progressions.power_to_unit k _ x nz hx
  let p := (3^k).totient
  have pp : 0 < p := Nat.totient_pos.mpr (by positivity)
  have short : j%p < 3^k := lt_of_lt_of_le (Nat.mod_lt j pp) (Nat.totient_le _)
  have per : 2^p ≡ 1 [MOD 3^k] :=
    Nat.ModEq.pow_totient ((by decide : Nat.Coprime 2 3).pow_right k)
  have red : 2^(j%p) ≡ 2^j [MOD 3^k] := by
    calc
      _ ≡ 2^(j%p)*2^(p*(j/p)) [MOD 3^k] := by
        rw [pow_mul]
        simpa using ((per.pow (j/p)).mul_left (2^(j%p))).symm
      _ = _ := by rw [← pow_add,Nat.mod_add_div]
  refine ⟨j%p+L,by unfold L; omega,?_,?_⟩
  · exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  intro w hw
  have same : w ≡ u [MOD 3^k] := by
    apply Nat.ModEq.add_right_cancel' 1
    change (w+1)%3^k = (u+1)%3^k
    rw [Nat.mod_eq_zero_of_dvd hw,up,pow_succ,Nat.mul_mod_right]
  rw [pow_add,mul_assoc]
  exact (red.mul (same.mul_left _)).trans h

def ternaryBound (q k x : ℕ) :=
  24*q*q + 6*q + (4*q+1)*3^k + Nat.log 2 x

variable [NeZero q]

theorem uniform_time_ternary (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    (k x m : ℕ) (hx : x%3 ≠ 0) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ ternaryBound q k x ∧ run (x+q*3^k*j) t=m := by
  obtain ⟨i,n,period,hn,hn2,size⟩ := mixed_period h2
  obtain ⟨y,s,ry,hs,ys⟩ : ∃ y s : ℕ, (y+1)%3=0 ∧ s≤1 ∧ run y s=m := by
    by_cases h : m%3=2
    · exact ⟨m,0,by omega,by omega,rfl⟩
    exact ⟨2*m,1,by omega,by omega,by simp only [run,step]; split <;> omega⟩
  obtain ⟨e,he,le⟩ := lift_all i y ry
  have ready : (4^e*y+1)%3^(i+1)=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (pow_dvd_pow 3 (by omega : i+1 ≤ i+2)) (Nat.dvd_of_mod_eq_zero le))
  obtain ⟨a,ha,big,turn⟩ := turn_unit k x hx
  have unit : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr h2
  obtain ⟨v,hv⟩ := (unit.pow a).exists_right_inv
  obtain ⟨z,t,ez,rz,ht,runz⟩ := coprime_ready period hn hn2 size h2 h3 ready (v*x)
  obtain ⟨f,hf,ef,rf⟩ := raise_ready period hn rz k
  let w := 2^a*(4^f*z)
  have eq : (w : ZMod q) = x := by
    simp only [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ez,ef,mul_one,one_mul,← mul_assoc,hv]
  have congr : w ≡ x [MOD 3^k] := turn _ (dvd_trans
    (pow_dvd_pow 3 (by omega : k ≤ i+k+1)) (Nat.dvd_of_mod_eq_zero rf))
  have pz : 0 < z := by
    by_contra! h
    have := Nat.one_lt_pow (n := i+1) (by omega) (by norm_num : 1 < 3)
    rw [show z=0 by omega,zero_add,Nat.mod_eq_of_lt this] at rz
    omega
  have high : x ≤ w := big.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have dvd : q*3^k ∣ w-x := (h3.symm.pow_right k).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
      ((ZMod.natCast_eq_natCast_iff' w x q).mp eq)))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq congr))
  refine ⟨(w-x)/(q*3^k),a+2*f+t+2*e+s,?_,?_⟩
  · have := Nat.mul_le_mul_left (3^i) hn2
    have := Nat.mul_le_mul_right (3^k) size
    rw [pow_succ] at he
    unfold ternaryBound
    rw [add_mul,one_mul,mul_assoc 4]
    rw [mul_assoc 2] at this
    omega
  · rw [Nat.mul_div_cancel' dvd,Nat.add_sub_cancel' high,run_add,run_add,run_add,run_add]
    unfold w
    rw [run_double,run_four_pow,runz,run_four_pow,ys]

end Collatz.Steer
