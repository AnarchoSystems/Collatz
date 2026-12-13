import Sieve.Steer

/-! Explicit inverse steering on cyclic rings via two affine permutations. -/
namespace Collatz.Steer

variable {q : ℕ} [NeZero q]

/-- One seed in each coset suffices when translation may be a nonunit. -/
private theorem translates {S : Finset (ZMod q)} {d : ZMod q}
    (seed : ∀ y, ∃ x ∈ S, d ∣ y-x) (add : ∀ x ∈ S, x+d ∈ S) :
    S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro y
  obtain ⟨x,hx,z,hz⟩ := seed y
  have iter (n : ℕ) : x + d*n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [mul_add,add_assoc] using add _ ih
  have h := iter z.val
  rwa [ZMod.natCast_zmod_val, ← hz, add_sub_cancel] at h

/-- Two affine maps with a common intercept. Swapping their order
produces a constant difference, even over rings with zero divisors. -/
theorem affine_full_seeded {a b c : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    {S : Finset (ZMod q)} (seed : ∀ y, ∃ x ∈ S, (a-b)*c ∣ y-x)
    (f : ∀ x ∈ S, a*x+c ∈ S) (g : ∀ x ∈ S, b*x+c ∈ S) :
    S = Finset.univ := by
  have inj : Function.Injective (fun x => b*(a*x+c)+c) := by
    intro x y h
    exact ha.mul_left_cancel (add_right_cancel
      (hb.mul_left_cancel (add_right_cancel h)))
  have eq : S.image (fun x => b*(a*x+c)+c) = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr (fun x hx => g _ (f x hx)))
      (by rw [Finset.card_image_of_injective _ inj])
  apply translates seed
  intro x hx
  rw [← eq] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  convert f _ (g y hy) using 1
  ring

theorem affine_full {a b c : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (diff : IsUnit ((a-b)*c)) {S : Finset (ZMod q)} (ne : S.Nonempty)
    (f : ∀ x ∈ S, a*x+c ∈ S) (g : ∀ x ∈ S, b*x+c ∈ S) :
    S = Finset.univ := by
  obtain ⟨x,hx⟩ := ne
  exact affine_full_seeded ha hb (fun _ => ⟨x,hx,diff.dvd⟩) f g

/-- If each round permits either affine map, q−1 rounds suffice. -/
theorem affine_cover_seeded {a b c : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (P : ℕ → ZMod q → Prop)
    (start : ∀ y, ∃ x, P 0 x ∧ (a-b)*c ∣ y-x) (keep : ∀ k x, P k x → P (k+1) x)
    (f : ∀ k x, P k x → P (k+1) (a*x+c))
    (g : ∀ k x, P k x → P (k+1) (b*x+c)) (y : ZMod q) :
    P (q-1) y := by
  classical
  let S (k : ℕ) := Finset.univ.filter (P k)
  have mem (k x) : x ∈ S k ↔ P k x := by simp [S]
  have seed (k : ℕ) (y : ZMod q) : ∃ x ∈ S k, (a-b)*c ∣ y-x := by
    obtain ⟨x,hx,d⟩ := start y
    refine ⟨x,(mem _ _).mpr ?_,d⟩
    induction k with
    | zero => exact hx
    | succ k ih => exact keep _ _ ih
  have size (k : ℕ) (hk : k < q) : k+1 ≤ (S k).card := by
    induction k with
    | zero =>
      obtain ⟨x,h,_⟩ := start 0
      exact Finset.card_pos.mpr ⟨x,(mem _ _).mpr h⟩
    | succ k ih =>
      have lower := ih (by omega)
      have sub : S k ⊆ S (k+1) := fun x hx =>
        (mem _ _).mpr (keep _ _ ((mem _ _).mp hx))
      by_cases eq : S k = S (k+1)
      · have full := affine_full_seeded ha hb (seed k)
          (fun x hx => by rw [eq]; exact (mem _ _).mpr (f _ _ ((mem _ _).mp hx)))
          (fun x hx => by rw [eq]; exact (mem _ _).mpr (g _ _ ((mem _ _).mp hx)))
        rw [← eq,full,Finset.card_univ,ZMod.card]
        omega
      · exact Nat.succ_le_of_lt (lt_of_le_of_lt lower
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)))
  have pos := NeZero.pos q
  have h := size (q-1) (by omega)
  have eq := Finset.eq_of_subset_of_card_le (Finset.subset_univ (S (q-1)))
    (by rw [Finset.card_univ,ZMod.card]; omega)
  exact (mem _ _).mp (by rw [eq]; simp)

theorem affine_cover {a b c : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    (diff : IsUnit ((a-b)*c)) (P : ℕ → ZMod q → Prop)
    (start : ∃ x, P 0 x) (keep : ∀ k x, P k x → P (k+1) x)
    (f : ∀ k x, P k x → P (k+1) (a*x+c))
    (g : ∀ k x, P k x → P (k+1) (b*x+c)) (y : ZMod q) :
    P (q-1) y := by
  obtain ⟨x,hx⟩ := start
  exact affine_cover_seeded ha hb P (fun _ => ⟨x,hx,diff.dvd⟩) keep f g y

/-- Match a ternary digit while prescribing one of two exponents mod n. -/
private theorem digit {n r j : ℕ} (hn : n%3 ≠ 0) (hr : r<3) (hj : j≤1) :
    ∃ s < 3, (j+n*s)%3 = r := by
  have cases : n%3 = 1 ∨ n%3 = 2 := by omega
  rcases cases with h|h
  · refine ⟨(r+3-j)%3,by omega,?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h, one_mul]; omega
  · refine ⟨(j+3-r)%3,by omega,?_⟩
    rw [Nat.add_mod, Nat.mul_mod, h]; omega

omit [NeZero q] in
/-- A ready input admits both multiplier choices independently of its
residue. n is any period of 4^(3^i) prime to three. -/
theorem choose_step {i n : ℕ} (period : ((4 : ZMod q)^(3^i))^n = 1)
    (hn : n%3 ≠ 0) (hn2 : 2≤n) {y : ℕ} (hy : (y+1)%3^(i+1)=0) (j : ℕ) (hj : j≤1) :
    ∃ z t : ℕ, (z+1)%3^(i+1)=0 ∧ run z t=y ∧ t ≤ 2*3^(i+1)*n ∧
      3*(z : ZMod q)+1 = 2*((4 : ZMod q)^(3^i))^j*y := by
  obtain ⟨r,hr,l⟩ := lift i y hy
  obtain ⟨s,hs,eq⟩ := digit hn hr hj
  let e := 3^i*(j+n*s)
  have he : e = 3^i*r + 3^(i+1)*((j+n*s)/3) := by
    rw [pow_succ, mul_assoc (3^i), ← mul_add, ← eq, Nat.mod_add_div]
  have ok : (4^e*y+1)%3^(i+2)=0 := by
    rw [he]; exact shift _ _ _ _ l
  obtain ⟨a,b,c⟩ := back_step i y e ok
  refine ⟨_,_,b,c,?_,?_⟩
  · have u : n*s ≤ n*2 := Nat.mul_le_mul_left _ (by omega)
    have v := Nat.mul_lt_mul_of_pos_left (show j+n*s < 3*n by omega)
      (show 0 < 3^i by positivity)
    rw [show 2*3^(i+1)*n = 2*(3^i*(3*n)) by ring]
    unfold e
    omega
  · have h := congrArg (fun x : ℕ => (x : ZMod q)) a
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h
    rw [h]
    unfold e
    rw [pow_mul,pow_add,pow_mul _ n,period,one_pow,mul_one]

theorem composite_seeded {i n : ℕ} (period : ((4 : ZMod q)^(3^i))^n = 1)
    (hn : n%3 ≠ 0) (hn2 : 2≤n) (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    {m B : ℕ} (seed : ∀ y : ZMod q, ∃ z t : ℕ,
      (1-(4 : ZMod q)^(3^i)) ∣ y-z ∧ (z+1)%3^(i+1)=0 ∧ t ≤ B ∧ run z t=m) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+1)=0 ∧
      t ≤ B + (q-1)*(2*3^(i+1)*n) ∧ run z t=m := by
  obtain ⟨u,hu⟩ := h3.exists_left_inv
  have unit : IsUnit u := IsUnit.of_mul_eq_one _ hu
  let G := (4 : ZMod q)^(3^i)
  let P (k : ℕ) (v : ZMod q) := ∃ z t : ℕ, (z : ZMod q)=v ∧ (z+1)%3^(i+1)=0 ∧
      t ≤ B + k*(2*3^(i+1)*n) ∧ run z t=m
  have stepP (j : ℕ) (hj : j≤1) (k : ℕ) (v : ZMod q) (h : P k v) :
      P (k+1) (u*2*G^j*v + -u) := by
    obtain ⟨y,t,rfl,ready,ht,runy⟩ := h
    obtain ⟨z,s,rz,runz,hs,eq⟩ := choose_step period hn hn2 ready j hj
    refine ⟨z,s+t,?_,rz,by rw [Nat.succ_mul]; omega,by rw [run_add,runz,runy]⟩
    change 3*(z : ZMod q)+1 = 2*G^j*y at eq
    calc
      (z : ZMod q) = u*(3*z+1)-u := by rw [mul_add,← mul_assoc,hu]; ring
      _ = _ := by rw [eq]; ring
  have ug : IsUnit G := ((show IsUnit (4 : ZMod q) by
    convert h2.mul h2 using 1; norm_num).pow _)
  refine affine_cover_seeded (c := -u) (unit.mul h2) ((unit.mul h2).mul ug) P ?_ ?_ ?_ ?_ x
  · intro y
    obtain ⟨z,t,d,r,h,e⟩ := seed y
    refine ⟨_,⟨z,t,rfl,r,by simpa using h,e⟩,?_⟩
    rw [show (u*2-u*2*G)*(-u) = (1-G)*(u*2*(-u)) by ring]
    exact dvd_trans (mul_dvd_mul dvd_rfl (isUnit_iff_dvd_one.mp ((unit.mul h2).mul unit.neg)))
      (by rw [mul_one]; exact d)
  · rintro k v ⟨z,t,e,r,h,a⟩
    exact ⟨z,t,e,r,by rw [Nat.succ_mul]; omega,a⟩
  · simpa using stepP 0 (by decide)
  · simpa using stepP 1 (by decide)

theorem composite_ready {i n : ℕ} (period : ((4 : ZMod q)^(3^i))^n = 1)
    (hn : n%3 ≠ 0) (hn2 : 2≤n) (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    (sep : IsUnit (1-(4 : ZMod q)^(3^i)))
    {m : ℕ} (hm : (m+1)%3^(i+1)=0) (x : ZMod q) :
    ∃ z t : ℕ, (z : ZMod q)=x ∧ (z+1)%3^(i+1)=0 ∧
      t ≤ (q-1)*(2*3^(i+1)*n) ∧ run z t=m := by
  simpa using composite_seeded period hn hn2 h2 h3 (m := m) (B := 0)
    (fun _ => ⟨m,0,sep.dvd,hm,le_rfl,rfl⟩) x

def compositeBound (q i n x : ℕ) :=
  2*(3^i*n*x) + (q-1)*(2*3^(i+1)*n) + 2*3^(i+1)

/-- Composite analogue of uniform_time_level. Neither the target nor
the starting residue needs to be a unit modulo q. -/
theorem uniform_time_composite {i n : ℕ} (period : ((4 : ZMod q)^(3^i))^n = 1)
    (hn : n%3 ≠ 0) (hn2 : 2≤n) (h2 : IsUnit (2 : ZMod q)) (h3 : IsUnit (3 : ZMod q))
    (sep : IsUnit (1-(4 : ZMod q)^(3^i)))
    (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ compositeBound q i n x ∧ run (x+q*j) t=m := by
  obtain ⟨y,s,ry,hs,ys⟩ : ∃ y s : ℕ, (y+1)%3=0 ∧ s≤1 ∧ run y s=m := by
    by_cases h : m%3=2
    · exact ⟨m,0,by omega,by omega,rfl⟩
    exact ⟨2*m,1,by omega,by omega,by simp only [run,step]; split <;> omega⟩
  obtain ⟨e,he,le⟩ := lift_all i y ry
  have ready : (4^e*y+1)%3^(i+1)=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (pow_dvd_pow 3 (by omega : i+1 ≤ i+2)) (Nat.dvd_of_mod_eq_zero le))
  obtain ⟨z,t,ez,rz,ht,runz⟩ := composite_ready period hn hn2 h2 h3 sep ready x
  let w := 4^(3^i*n*x)*z
  have eq : (w : ZMod q) = x := by
    simp only [w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [pow_mul,pow_mul,period,one_pow,one_mul,ez]
  have pz : 0 < z := by
    by_contra! h
    have := Nat.one_lt_pow (n := i+1) (by omega) (by norm_num : 1 < 3)
    rw [show z=0 by omega,zero_add,Nat.mod_eq_of_lt this] at rz
    omega
  have big : x ≤ w := by
    have lt : x < 4^x := Nat.lt_pow_self (by norm_num)
    exact le_trans lt.le (le_trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left x (by positivity : 0<3^i*n)))
      (Nat.le_mul_of_pos_right _ pz))
  have dvd : q ∣ w-x := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq
    ((ZMod.natCast_eq_natCast_iff' w x q).mp eq))
  refine ⟨(w-x)/q,2*(3^i*n*x)+t+2*e+s,by unfold compositeBound; omega,?_⟩
  rw [Nat.mul_div_cancel' dvd,Nat.add_sub_cancel' big,run_add,run_add,run_add]
  unfold w
  rw [run_four_pow,runz,run_four_pow,ys]

theorem twentyFive (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ compositeBound 25 0 10 x ∧ run (x+25*j) t=m :=
  uniform_time_composite (by decide) (by decide) (by decide)
    (IsUnit.of_mul_eq_one 13 (by decide)) (IsUnit.of_mul_eq_one 17 (by decide))
    (IsUnit.of_mul_eq_one 8 (by decide)) x m hm

theorem sixtyFive (x m : ℕ) (hm : m%3 ≠ 0) :
    ∃ j t, t ≤ compositeBound 65 1 2 x ∧ run (x+65*j) t=m :=
  uniform_time_composite (by decide) (by decide) (by decide)
    (IsUnit.of_mul_eq_one 33 (by decide)) (IsUnit.of_mul_eq_one 22 (by decide))
    (IsUnit.of_mul_eq_one 33 (by decide)) x m hm

/-- Exact obstruction for the pair of residue maps. From −b the
reachable residues stay in −b plus the ideal generated by b(1−G).
This statement makes no assertion about other inverse moves. -/
theorem affine_trap {u G b : ZMod q} (hu : u*3=1)
    (bad : ¬ IsUnit (b*(1-G))) :
    ∃ S : Finset (ZMod q), -b ∈ S ∧ 1-b ∉ S ∧
      (∀ x ∈ S, u*2*x-u*b ∈ S) ∧ (∀ x ∈ S, u*2*G*x-u*b ∈ S) := by
  classical
  let S := Finset.univ.filter (fun x : ZMod q => b*(1-G) ∣ x+b)
  have mem (x) : x ∈ S ↔ b*(1-G) ∣ x+b := by simp [S]
  refine ⟨S, (mem _).mpr (by simp), ?_, ?_, ?_⟩
  · rw [mem,sub_add_cancel]
    exact fun h => bad (isUnit_of_dvd_one h)
  · intro x hx
    apply (mem _).mpr
    rw [show u*2*x-u*b+b = u*2*(x+b) by linear_combination -b*hu]
    exact dvd_mul_of_dvd_right ((mem _).mp hx) _
  · intro x hx
    apply (mem _).mpr
    rw [show u*2*G*x-u*b+b = u*2*G*(x+b)+u*2*(b*(1-G)) by linear_combination -b*hu]
    exact dvd_add (dvd_mul_of_dvd_right ((mem _).mp hx) _) (dvd_mul_left _ _)

end Collatz.Steer
