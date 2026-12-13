import Sieve.Composite

/-! Steering when the order of four is a power of three. -/
namespace Collatz.Steer

/-- After taking the inverse odd step, the lower power of four
restores the lost ternary digit. -/
theorem restore (i y z : ℕ) (hy : (y+1)%3^(i+3)=0)
    (hz : 3*z+1 = 2*4^(3^(i+1))*y) :
    (4^(3^i)*z+1)%3^(i+2)=0 := by
  obtain ⟨w,hw,w3⟩ := four_pow_three_pow i
  obtain ⟨v,hv,v3⟩ := four_pow_three_pow (i+1)
  obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero hy
  have eq : z+1 = 3^(i+1)*(2*(3*t+v*y)) := by
    rw [hv] at hz
    rw [show 3^(i+3) = 3^(i+1)*9 by ring] at ht
    rw [show 3^(i+1+1) = 3^(i+1)*3 by ring] at hz
    generalize 3^(i+1) = P at *
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    linear_combination hz + 2 * ht
  have my : y%3=2 := by rw [pow_succ, Nat.mul_right_comm] at ht; omega
  have mz : z%3=2 := by rw [pow_succ, Nat.mul_right_comm] at eq; omega
  rw [hw,show (1+3^(i+1)*w)*z+1 = z+1+3^(i+1)*(w*z) by ring,eq,← Nat.mul_add]
  apply Nat.mod_eq_zero_of_dvd
  rw [pow_succ 3 (i+1)]
  apply Nat.mul_dvd_mul_left
  apply Nat.dvd_of_mod_eq_zero
  have a : v*y%3=2 := by rw [Nat.mul_mod,v3,my]
  have b : w*z%3=2 := by rw [Nat.mul_mod,w3,mz]
  omega

variable {q i : ℕ}

/-- Two choices at the same readiness level, with the multiplier
applied after division by three. -/
theorem floating_step (period : (4 : ZMod q)^(3^(i+1)) = 1)
    {y : ℕ} (hy : (y+1)%3^(i+2)=0) (j : ℕ) (hj : j≤1) :
    ∃ z t : ℕ, (z+1)%3^(i+2)=0 ∧ run z t=y ∧ t ≤ 20*3^i+1 ∧
      3*(z : ZMod q) = ((4 : ZMod q)^(3^i))^j*(2*y-1) := by
  obtain ⟨r,hr,l⟩ := lift (i+1) y hy
  let Y := 4^(3^(i+1)*r)*y
  have eqY : (Y : ZMod q) = y := by
    simp only [Y,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul,period,one_pow,one_mul]
  have cost : 3^(i+1)*r ≤ 3^i*6 := by
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · obtain ⟨eq,ready,runz⟩ := back_step (i+1) y _ l
    refine ⟨_,_,ready,runz,by omega,?_⟩
    rw [pow_zero,one_mul,eq_sub_iff_add_eq]
    have h := congrArg (fun x : ℕ => (x : ZMod q)) eq
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h
    rw [h,mul_assoc]
    exact congrArg (fun v => 2*v) (by simpa [Y] using eqY)
  · have ok : (4^(3^(i+1))*Y+1)%3^(i+2)=0 := by
      have low := Nat.mod_eq_zero_of_dvd (dvd_trans
        (pow_dvd_pow 3 (by omega : i+2 ≤ i+1+2)) (Nat.dvd_of_mod_eq_zero l))
      have base : (4^0*Y+1)%3^(i+2)=0 := by rw [pow_zero,one_mul]; exact low
      simpa only [zero_add,mul_one] using shift i 0 Y 1 base
    obtain ⟨eq,_,runz⟩ := back_step i Y _ ok
    refine ⟨_,2*3^i+(2*3^(i+1)+1)+2*(3^(i+1)*r),restore i Y _ l eq,?_,?_,?_⟩
    · rw [run_add,run_add,run_four_pow,runz]
      exact run_four_pow _ _
    · rw [pow_succ] at cost ⊢
      omega
    · have h := congrArg (fun x : ℕ => (x : ZMod q)) eq
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        period,eqY,mul_one] at h
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_one,mul_left_comm]
      rw [eq_sub_iff_add_eq.mpr h]

variable [NeZero q]

theorem floating_seeded (period : (4 : ZMod q)^(3^(i+1)) = 1)
    (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    {m B : ℕ} (seed : ∀ y : ZMod q, ∃ z t : ℕ,
      (1-(4 : ZMod q)^(3^i)) ∣ y-z ∧ (z+1)%3^(i+2)=0 ∧ t ≤ B ∧ run z t=m) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+2)=0 ∧
      t ≤ B + (q-1)*(20*3^i+1) ∧ run z t=m := by
  obtain ⟨u,hu⟩ := h3.exists_left_inv
  have unit : IsUnit u := IsUnit.of_mul_eq_one _ hu
  let G := (4 : ZMod q)^(3^i)
  let P (k : ℕ) (v : ZMod q) := ∃ z t : ℕ, 2*(z : ZMod q)-1=v ∧ (z+1)%3^(i+2)=0 ∧
      t ≤ B + k*(20*3^i+1) ∧ run z t=m
  have stepP (j : ℕ) (hj : j≤1) (k : ℕ) (v : ZMod q) (h : P k v) :
      P (k+1) (u*2*G^j*v + -1) := by
    obtain ⟨y,t,rfl,ready,ht,runy⟩ := h
    obtain ⟨z,s,rz,runz,hs,eq⟩ := floating_step period ready j hj
    refine ⟨z,s+t,?_,rz,by rw [Nat.succ_mul]; omega,by rw [run_add,runz,runy]⟩
    change 3*(z : ZMod q) = G^j*(2*y-1) at eq
    rw [mul_assoc (u*2),← eq]
    linear_combination -2*(z : ZMod q)*hu
  have ug : IsUnit G := ((show IsUnit (4 : ZMod q) by
    convert h2.mul h2 using 1; norm_num).pow _)
  have seeds (v : ZMod q) : ∃ w, P 0 w ∧ (u*2-u*2*G)*(-1) ∣ v-w := by
    obtain ⟨r,hr⟩ := h2.exists_right_inv
    obtain ⟨z,t,d,ready,ht,e⟩ := seed (r*(v+1))
    refine ⟨_,⟨z,t,rfl,ready,by simpa using ht,e⟩,?_⟩
    rw [show (u*2-u*2*G)*(-1) = -(u*2)*(1-G) by ring]
    obtain ⟨w,hw⟩ := ((unit.mul h2).neg).exists_right_inv
    obtain ⟨l,hl⟩ := d
    change r*(v+1)-z = (1-G)*l at hl
    refine ⟨w*(2*l),?_⟩
    calc
      _ = 2*(r*(v+1)-z) := by rw [mul_sub,← mul_assoc,hr]; ring
      _ = _ := by rw [hl]; linear_combination -2*(1-G)*l*hw
  have all := affine_cover_seeded (unit.mul h2) ((unit.mul h2).mul ug) P seeds (by
      rintro k v ⟨z,t,e,r,h,a⟩
      exact ⟨z,t,e,r,by rw [Nat.succ_mul]; omega,a⟩)
    (by simpa using stepP 0 (by decide)) (by simpa using stepP 1 (by decide)) (2*x-1)
  obtain ⟨z,t,eq,r,h,a⟩ := all
  exact ⟨z,t,h2.mul_left_cancel (sub_left_inj.mp eq),r,h,a⟩

theorem floating_ready (period : (4 : ZMod q)^(3^(i+1)) = 1)
    (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    (sep : IsUnit (1-(4 : ZMod q)^(3^i)))
    {m : ℕ} (hm : (m+1)%3^(i+2)=0) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+2)=0 ∧
      t ≤ (q-1)*(20*3^i+1) ∧ run z t=m := by
  simpa using floating_seeded period h2 h3 (m := m) (B := 0)
    (fun _ => ⟨m,0,sep.dvd,hm,le_rfl,rfl⟩) x

def floatingBound (q i x : ℕ) :=
  2*(3^(i+1)*x) + (q-1)*(20*3^i+1) + 2*3^(i+1)

theorem uniform_time_floating (period : (4 : ZMod q)^(3^(i+1)) = 1)
    (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    (sep : IsUnit (1-(4 : ZMod q)^(3^i)))
    (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound q i x ∧ run (x+q*j) t=m := by
  obtain ⟨y,s,ry,hs,ys⟩ : ∃ y s : ℕ, (y+1)%3=0 ∧ s≤1 ∧ run y s=m := by
    by_cases h : m%3=2
    · exact ⟨m,0,by omega,by omega,rfl⟩
    exact ⟨2*m,1,by omega,by omega,by simp only [run,step]; split <;> omega⟩
  obtain ⟨e,he,le⟩ := lift_all i y ry
  obtain ⟨z,t,ez,rz,ht,runz⟩ := floating_ready period h2 h3 sep le x
  let w := 4^(3^(i+1)*x)*z
  have eq : (w : ZMod q) = x := by
    simp only [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul,period,one_pow,one_mul,ez]
  have pz : 0 < z := by
    by_contra! h
    have := Nat.one_lt_pow (n := i+2) (by omega) (by norm_num : 1 < 3)
    rw [show z=0 by omega,zero_add,Nat.mod_eq_of_lt this] at rz
    omega
  have big : x ≤ w := by
    have lt : x < 4^x := Nat.lt_pow_self (by norm_num)
    exact le_trans lt.le (le_trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left x (by positivity : 0<3^(i+1))))
      (Nat.le_mul_of_pos_right _ pz))
  have dvd : q ∣ w-x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    ((ZMod.natCast_eq_natCast_iff' w x q).mp eq))
  refine ⟨(w-x)/q,2*(3^(i+1)*x)+t+2*e+s,by unfold floatingBound; omega,?_⟩
  rw [Nat.mul_div_cancel' dvd,Nat.add_sub_cancel' big,run_add,run_add,run_add]
  unfold w
  rw [run_four_pow,runz,run_four_pow,ys]

theorem uniform_time_exceptional [Fact q.Prime] (h5 : 5 ≤ q)
    (order : orderOf (4 : ZMod q) = 3^(i+1)) (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound q i x ∧ run (x+q*j) t=m := by
  obtain ⟨h2,h3,_⟩ := small_ne_zero (q := q) h5 0
  refine uniform_time_floating (by rw [← order,pow_orderOf_eq_one])
    (isUnit_iff_ne_zero.mpr h2) (isUnit_iff_ne_zero.mpr h3) ?_ x m hm
  apply isUnit_iff_ne_zero.mpr
  intro h
  have div := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp h).symm
  rw [order] at div
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by positivity) div))
    (Nat.pow_lt_pow_right (by decide) (by omega))

theorem floating7 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound 7 0 x ∧ run (x+7*j) t=m :=
  uniform_time_floating (by decide)
    (IsUnit.of_mul_eq_one 4 (by decide)) (IsUnit.of_mul_eq_one 5 (by decide))
    (IsUnit.of_mul_eq_one 2 (by decide)) x m hm

theorem floating19 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound 19 1 x ∧ run (x+19*j) t=m :=
  uniform_time_floating (by decide)
    (IsUnit.of_mul_eq_one 10 (by decide)) (IsUnit.of_mul_eq_one 13 (by decide))
    (IsUnit.of_mul_eq_one 3 (by decide)) x m hm

theorem floating73 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound 73 1 x ∧ run (x+73*j) t=m :=
  uniform_time_floating (by decide)
    (IsUnit.of_mul_eq_one 37 (by decide)) (IsUnit.of_mul_eq_one 49 (by decide))
    (IsUnit.of_mul_eq_one 22 (by decide)) x m hm

theorem floating163 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound 163 3 x ∧ run (x+163*j) t=m :=
  uniform_time_floating (by decide)
    (IsUnit.of_mul_eq_one 82 (by decide)) (IsUnit.of_mul_eq_one 109 (by decide))
    (IsUnit.of_mul_eq_one 144 (by decide)) x m hm

theorem floating1387 (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ floatingBound 1387 1 x ∧ run (x+1387*j) t=m :=
  uniform_time_floating (by decide)
    (IsUnit.of_mul_eq_one 694 (by decide)) (IsUnit.of_mul_eq_one 925 (by decide))
    (IsUnit.of_mul_eq_one 22 (by decide)) x m hm

end Collatz.Steer
