import Sieve.Floating

/-! Steering at different powers of three via successive gcd quotients. -/
namespace Collatz.Steer

variable {q : ℕ}

/-- Equality in the smaller modulus supplies exactly the divisibility
needed to fill a coset of the swap difference. -/
theorem coset_dvd {a x y : ℕ} (h : (x : ZMod (q.gcd a)) = y) :
    (a : ZMod q) ∣ (y : ZMod q)-x := by
  obtain ⟨t,ht⟩ := ((ZMod.natCast_eq_natCast_iff x y _).mp h).dvd
  rw [Nat.gcd_eq_gcd_ab] at ht
  have eq := congrArg (fun z : ℤ => (z : ZMod q)) ht
  push_cast at eq
  rw [ZMod.natCast_self,zero_mul,zero_add] at eq
  exact ⟨_,eq.trans (mul_assoc _ _ _)⟩

def mixedCost (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => mixedCost q i + 4*3^i + (q-1)*(20*3^i+1)

theorem mixedCost_mono {b : ℕ} (le : b ≤ q) (i : ℕ) :
    mixedCost b i ≤ mixedCost q i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [mixedCost,mixedCost]
    exact Nat.add_le_add (Nat.add_le_add_right ih _)
      (Nat.mul_le_mul_right _ (by omega))

variable [NeZero q]

private theorem quotient_period (q i : ℕ) :
    (4 : ZMod (q.gcd (4^(3^i)-1)))^(3^i) = 1 := by
  let a := 4^(3^i)-1
  have ha := (ZMod.natCast_eq_zero_iff a (q.gcd a)).mpr (Nat.gcd_dvd_right q a)
  change ((4^(3^i)-1 : ℕ) : ZMod (q.gcd a)) = 0 at ha
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at ha
  exact sub_eq_zero.mp ha

private theorem quotient_seed (i : ℕ) (y : ZMod q) {z : ℕ}
    (h : (z : ZMod (q.gcd (4^(3^i)-1))) = y.val) :
    (1-(4 : ZMod q)^(3^i)) ∣ y-z := by
  have d := coset_dvd (q := q) (a := 4^(3^i)-1) h
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    ZMod.natCast_zmod_val] at d
  rw [← neg_sub,neg_dvd]
  exact d

/-- Descend one ternary level on the gcd quotient. Returning to the
higher level preserves the quotient class because its period divides 3^i. -/
theorem mixed_ready (i : ℕ) (period : (4 : ZMod q)^(3^i) = 1)
    (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {m : ℕ} (hm : (m+1)%3^(i+1)=0) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+1)=0 ∧
      t ≤ mixedCost q i ∧ run z t=m := by
  induction i generalizing q with
  | zero =>
    have unit : IsUnit (3 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 3 q).mpr h3
    have zero : (3 : ZMod q) = 0 := by
      rw [pow_zero,pow_one] at period
      linear_combination period
    exact ⟨m,0,unit.mul_left_cancel (by rw [zero,zero_mul,zero_mul]),hm,le_rfl,rfl⟩
  | succ i ih =>
    have u2 : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr h2
    have u3 : IsUnit (3 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 3 q).mpr h3
    rw [mixedCost]
    refine floating_seeded period u2 u3 ?_ x
    intro y
    let a := 4^(3^i)-1
    let b := q.gcd a
    have bq : b ∣ q := Nat.gcd_dvd_left q a
    have : NeZero b := ⟨(Nat.gcd_pos_of_pos_left a (NeZero.pos q)).ne'⟩
    have pb : (4 : ZMod b)^(3^i) = 1 := quotient_period q i
    have low := Nat.mod_eq_zero_of_dvd (dvd_trans
      (pow_dvd_pow 3 (by omega : i+1 ≤ i+1+1)) (Nat.dvd_of_mod_eq_zero hm))
    obtain ⟨z,t,ez,rz,ht,runz⟩ := ih pb (h2.of_dvd_right bq) (h3.of_dvd_right bq) low y.val
    obtain ⟨r,hr,l⟩ := lift i z rz
    let w := 4^(3^i*r)*z
    have ew : (w : ZMod b) = y.val := by
      simp only [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [pow_mul,pb,one_pow,one_mul,ez]
    refine ⟨w,2*(3^i*r)+t,?_,l,?_,by rw [run_add,run_four_pow,runz]⟩
    · exact quotient_seed i y ew
    · have := mixedCost_mono (Nat.le_of_dvd (NeZero.pos q) bq) i
      have := Nat.mul_le_mul_left (3^i) (by omega : r ≤ 2)
      omega

theorem mixedCost_le (i : ℕ) (q : ℕ) (pos : 0<q) : mixedCost q i ≤ 12*q*3^i := by
  induction i with
  | zero => simp [mixedCost]
  | succ i ih =>
    rw [mixedCost,pow_succ]
    have e : q-1+1=q := by omega
    have d := Nat.one_le_pow i 3 (by decide)
    nlinarith [Nat.mul_le_mul_left (q-1) d,congrArg (fun x => x*3^i) e]

private theorem split_three (t : ℕ) (ht : 0<t) :
    ∃ i n : ℕ, t = 3^i*n ∧ n%3 ≠ 0 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t%3=0
    · obtain ⟨i,n,e,h⟩ := ih (t/3) (by omega) (by omega)
      exact ⟨i+1,n,by rw [pow_succ,mul_right_comm,← e]; omega,h⟩
    exact ⟨0,t,by simp,h⟩

theorem mixed_period (h2 : Nat.Coprime 2 q) :
    ∃ i n : ℕ, ((4 : ZMod q)^(3^i))^n = 1 ∧ n%3 ≠ 0 ∧ 2≤n ∧ 3^i*n ≤ 2*q := by
  obtain ⟨i,k,e,hk⟩ := split_three q.totient (Nat.totient_pos.mpr (NeZero.pos q))
  have u : IsUnit (4 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 4 q).mpr (show Nat.Coprime 4 q from h2.pow_left 2)
  have p : (4 : ZMod q)^q.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,IsUnit.unit_spec] using
      congrArg (fun v : (ZMod q)ˣ => (v : ZMod q)) (ZMod.pow_totient u.unit)
  refine ⟨i,k*2,?_,by omega,by omega,?_⟩
  · rw [pow_mul _ k,← pow_mul _ (3^i),← e,p,one_pow]
  · rw [← mul_assoc,← e]; have := Nat.totient_le q; omega

/-- The non-ternary part of the period uses the original two inverse
moves. The mixed-order induction supplies their missing cosets. -/
theorem coprime_ready {i n : ℕ} (period : ((4 : ZMod q)^(3^i))^n = 1)
    (hn : n%3 ≠ 0) (hn2 : 2≤n) (size : 3^i*n ≤ 2*q)
    (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {m : ℕ} (hm : (m+1)%3^(i+1)=0) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+1)=0 ∧
      t ≤ 24*q*q ∧ run z t=m := by
  have u2 : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr h2
  have u3 : IsUnit (3 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 3 q).mpr h3
  have bound : 3^i ≤ q := by have := Nat.mul_le_mul_left (3^i) hn2; omega
  have seed (y : ZMod q) : ∃ z t : ℕ,
      (1-(4 : ZMod q)^(3^i)) ∣ y-z ∧ (z+1)%3^(i+1)=0 ∧ t ≤ 12*q*q ∧ run z t=m := by
    let a := 4^(3^i)-1
    let b := q.gcd a
    have bq : b ∣ q := Nat.gcd_dvd_left q a
    have : NeZero b := ⟨(Nat.gcd_pos_of_pos_left a (NeZero.pos q)).ne'⟩
    have pb : (4 : ZMod b)^(3^i) = 1 := quotient_period q i
    obtain ⟨z,t,ez,rz,ht,runz⟩ := mixed_ready i pb (h2.of_dvd_right bq)
      (h3.of_dvd_right bq) hm y.val
    refine ⟨z,t,?_,rz,?_,runz⟩
    · exact quotient_seed i y ez
    · exact ht.trans ((mixedCost_mono (Nat.le_of_dvd (NeZero.pos q) bq) i).trans
        ((mixedCost_le i q (NeZero.pos q)).trans (Nat.mul_le_mul_left _ bound)))
  obtain ⟨z,t,e,r,h,a⟩ := composite_seeded period hn hn2 u2 u3 seed x
  refine ⟨z,t,e,r,?_,a⟩
  have c : 2*3^(i+1)*n ≤ 12*q := by rw [pow_succ]; nlinarith
  have := Nat.mul_le_mul (Nat.sub_le q 1) c
  nlinarith

/-- Uniform in the target. The last lift rounds the digit length of x
up to a positive multiple of a period. -/
def coprimeBound (q x : ℕ) := 24*q*q + 10*q + 2*Nat.log 4 x

theorem uniform_time_coprime (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ coprimeBound q x ∧ run (x+q*j) t=m := by
  obtain ⟨i,n,period,hn,hn2,size⟩ := mixed_period h2
  obtain ⟨y,s,ry,hs,ys⟩ : ∃ y s : ℕ, (y+1)%3=0 ∧ s≤1 ∧ run y s=m := by
    by_cases h : m%3=2
    · exact ⟨m,0,by omega,by omega,rfl⟩
    exact ⟨2*m,1,by omega,by omega,by simp only [run,step]; split <;> omega⟩
  obtain ⟨e,he,le⟩ := lift_all i y ry
  have ready : (4^e*y+1)%3^(i+1)=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (pow_dvd_pow 3 (by omega : i+1 ≤ i+2)) (Nat.dvd_of_mod_eq_zero le))
  obtain ⟨z,t,ez,rz,ht,runz⟩ := coprime_ready period hn hn2 size h2 h3 ready x
  let p := 3^i*n
  let k := Nat.log 4 x / p + 1
  have pp : 0 < p := by unfold p; positivity
  have limits : Nat.log 4 x < p*k ∧ p*k ≤ Nat.log 4 x + 2*q := by
    have := Nat.div_add_mod (Nat.log 4 x) p
    have := Nat.mod_lt (Nat.log 4 x) pp
    change p ≤ 2*q at size
    unfold k
    rw [Nat.mul_add,mul_one]
    omega
  let w := 4^(p*k)*z
  have eq : (w : ZMod q) = x := by
    simp only [w,p,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul,pow_mul,period,one_pow,one_mul,ez]
  have pz : 0 < z := by
    by_contra! h
    have := Nat.one_lt_pow (n := i+1) (by omega) (by norm_num : 1 < 3)
    rw [show z=0 by omega,zero_add,Nat.mod_eq_of_lt this] at rz
    omega
  have big : x ≤ w := by
    have lt : x < 4^(Nat.log 4 x + 1) := Nat.lt_pow_succ_log_self (by decide) _
    exact le_trans lt.le (le_trans (Nat.pow_le_pow_right (by norm_num) limits.1)
      (Nat.le_mul_of_pos_right _ pz))
  have dvd : q ∣ w-x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    ((ZMod.natCast_eq_natCast_iff' w x q).mp eq))
  refine ⟨(w-x)/q,2*(p*k)+t+2*e+s,?_,?_⟩
  · have := Nat.mul_le_mul_left (3^i) hn2
    rw [pow_succ] at he
    unfold coprimeBound
    omega
  · rw [Nat.mul_div_cancel' dvd,Nat.add_sub_cancel' big,run_add,run_add,run_add]
    unfold w
    rw [run_four_pow,runz,run_four_pow,ys]

theorem mixed133 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ coprimeBound 133 x ∧ run (x+133*j) t=m :=
  uniform_time_coprime (by decide) (by decide) x m hm

end Collatz.Steer
