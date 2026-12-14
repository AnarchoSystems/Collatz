import Collatz.ABC

namespace Collatz.PeakRadical

variable {X T : Nat → Nat} {n i j p B M : Nat} {S : List Nat}

/-- T records cumulative shortcut time at the odd phases X. -/
def Chain (X T : Nat → Nat) (n : Nat) :=
  (∀ i, i ≤ n → 0 < X i) ∧
  ∀ i, i < n → T i < T (i+1) ∧
    3 * X i + 1 = 2^(T (i+1) - T i) * X (i+1)

private theorem time_le (h : Chain X T n) (ij : i ≤ j) (jn : j ≤ n) :
    T i ≤ T j := by
  induction j with
  | zero => rw [show i = 0 by omega]; omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with e | l
    · rw [e]; omega
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h.2 j jn).1)

private theorem correction (h : Chain X T n) (ij : i ≤ j) (jn : j ≤ n) :
    ∃ c, (i < j → 0 < c) ∧ c + 2^(T j - T i) ≤ 3^(T j - T i) ∧
      3^(j-i) * X i + c = 2^(T j - T i) * X j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact ⟨0, by omega, by simp, by simp⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with e | l
    · rw [e]
      exact ⟨0, by omega, by simp, by simp⟩
    obtain ⟨c,_,b,f⟩ := ih (by omega) (by omega)
    obtain ⟨lt,g⟩ := h.2 j jn
    have u := time_le h (i:=i) (j:=j) (by omega) (by omega)
    let d := T j - T i
    let a := T (j+1) - T j
    have pa : 1 ≤ a := by unfold a; omega
    have z : T (j+1) - T i = d + a := by unfold d a; omega
    refine ⟨3*c + 2^d, by intro _; have q : 0 < 2^d := Nat.pow_pos (by decide); omega, ?_, ?_⟩
    · rw [z,Nat.pow_add,Nat.pow_add]
      have r : 2^a + 1 ≤ 3^a := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : a ≠ 0)
      have s := Nat.mul_le_mul_right (2^a + 1) b
      have v : 3 ≤ 2^a + 1 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) pa
        omega
      apply Nat.le_trans _ (Nat.le_trans s (Nat.mul_le_mul_left _ r))
      rw [Nat.add_mul,Nat.mul_add (2^d)]
      have := Nat.mul_le_mul_left c v
      omega
    · rw [z,Nat.pow_add,Nat.mul_assoc,← g,show j+1-i = j-i+1 by omega,
        Nat.pow_succ,Nat.mul_right_comm, Nat.mul_add (2^d),Nat.mul_one]
      have f : 3^(j-i) * X i + c = 2^d * X j := f
      rw [Nat.mul_left_comm (2^d),← f,Nat.mul_add]
      omega

theorem hit_gap (h : Chain X T n) (ij : i < j) (jn : j ≤ n)
    (u : p ∣ X i) (v : p ∣ X j) : p ≤ 3^(T j - T i) := by
  obtain ⟨c,pc,b,f⟩ := correction h (Nat.le_of_lt ij) jn
  have w := Nat.dvd_trans v (Nat.dvd_mul_left _ (2^(T j - T i)))
  rw [← f] at w
  have q := (Nat.dvd_add_right (Nat.dvd_trans u (Nat.dvd_mul_left _ (3^(j-i))))).mp w
  exact Nat.le_trans (Nat.le_of_dvd (pc ij) q) (Nat.le_trans (Nat.le_add_right ..) b)

def mass (f : Nat → Nat) (k : Nat) := ((List.range k).map f).prod

private theorem next (f : Nat → Nat) (k : Nat) :
    mass f (k+1) = mass f k * f k := by
  simp [mass,List.range_succ]

def rad (S : List Nat) (x : Nat) := (S.map (fun p => p.gcd x)).prod

def Covers (S : List Nat) (x : Nat) := ∃ k, x ∣ rad S x ^ k


/-- The factor list can even include units or duplicates. -/
def Simple (S : List Nat) :=
  ∀ p ∈ S, ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem last_hit (h : Chain X T n)
    (hp : ∀ d, d ∣ p → d = 1 ∨ d = p) (j : Nat) (jn : j ≤ n+1) :
    mass (fun i => p.gcd (X i)) j = 1 ∨
    ∃ i, i < j ∧ p ∣ X i ∧
      mass (fun i => p.gcd (X i)) j ≤ 3^(T i - T 0) * p := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [next]
    rcases hp _ (Nat.gcd_dvd_left p (X j)) with e | e
    · rw [e,Nat.mul_one]
      rcases ih (by omega) with u | ⟨i,l,d,b⟩
      · exact Or.inl u
      exact Or.inr ⟨i,by omega,d,b⟩
    have d := Nat.gcd_dvd_right p (X j)
    rw [e] at d
    refine Or.inr ⟨j,by omega,d,?_⟩
    rw [e]
    apply Nat.mul_le_mul_right
    rcases ih (by omega) with u | ⟨i,l,di,b⟩
    · rw [u]
      exact Nat.pow_pos (by decide)
    have g := hit_gap h l (by omega) di d
    have a := time_le h (Nat.zero_le i) (by omega)
    have z := time_le h (Nat.le_of_lt l) (by omega)
    apply Nat.le_trans b
    rw [show T j - T 0 = (T i - T 0) + (T j - T i) by omega,Nat.pow_add]
    exact Nat.mul_le_mul_left _ g

private theorem separate (X : Nat → Nat) (p : Nat) (S : List Nat) (k : Nat) :
    mass (fun i => rad (List.cons p S) (X i)) k =
      mass (fun i => p.gcd (X i)) k * mass (fun i => rad S (X i)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next,next,next,ih]
    simp only [rad,List.map_cons,List.prod_cons]
    ac_rfl

theorem upper (h : Chain X T n) (peak : ∀ i, i ≤ n → X i ≤ X n)
    (hs : Simple S) :
    mass (fun i => rad S (X i)) (n+1) ≤ (3^(T n - T 0) * X n)^S.length := by
  induction S with
  | nil =>
    have one (k : Nat) : mass (fun i => rad List.nil (X i)) k = 1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [next,ih]; simp [rad]
    rw [one]
    exact Nat.le_refl _
  | cons p S ih =>
    rw [separate,List.length_cons,Nat.pow_succ,Nat.mul_comm _ (3^(T n - T 0) * X n)]
    apply Nat.mul_le_mul _ (ih (fun q hq => hs q (List.mem_cons_of_mem _ hq)))
    rcases last_hit h (hs p (by simp)) (n+1) (Nat.le_refl _) with u | ⟨i,l,d,b⟩
    · rw [u]
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (h.1 n (Nat.le_refl _))
    have v := time_le h (show i ≤ n by omega) (Nat.le_refl _)
    exact Nat.le_trans b (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_trans (Nat.le_of_dvd (h.1 i (by omega)) d) (peak i (by omega))))


private theorem growth (h : Chain X T n) (ij : i ≤ j) (jn : j ≤ n) :
    X j ≤ 2^(j-i) * X i ∧
    2^(T j - T i) * X j ≤ 4^(j-i) * X i := by
  induction j with
  | zero => rw [show i = 0 by omega]; simp
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with e | l
    · rw [e]; simp
    obtain ⟨u,v⟩ := ih (by omega) (by omega)
    obtain ⟨lt,g⟩ := h.2 j jn
    have q := h.1 j (by omega)
    have z := time_le h (i:=i) (j:=j) (by omega) (by omega)
    have b : 2 ≤ 2^(T (j+1) - T j) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ T (j+1) - T j)
    rw [show j+1-i = j-i+1 by omega,Nat.pow_succ,Nat.pow_succ,
      Nat.mul_right_comm _ 2 (X i),Nat.mul_right_comm _ 4 (X i)]
    refine ⟨?_,?_⟩
    · have r := Nat.mul_le_mul_right (X (j+1)) b
      omega
    rw [show T (j+1)-T i = (T j-T i)+(T (j+1)-T j) by omega,
      Nat.pow_add,Nat.mul_assoc,← g]
    have r := Nat.mul_le_mul_left (2^(T j-T i)) (show 3*X j+1 ≤ X j*4 by omega)
    rw [← Nat.mul_assoc] at r
    exact Nat.le_trans r (Nat.mul_le_mul_right 4 v)

private theorem rad_pos (S : List Nat) (x : Nat) (hx : 0 < x) : 0 < rad S x := by
  induction S with
  | nil => exact Nat.zero_lt_one
  | cons p S ih =>
    simp only [rad,List.map_cons,List.prod_cons]
    exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hx) ih

private theorem pair (abc : Diophantine.ABC 1 B) (h : Chain X T n)
    (cov : ∀ i, i ≤ n → Covers S (X i)) (cost : (36*B*2^n)^2 ≤ X n)
    (l : i < n) :
    X n ≤ (rad S (X i) * rad S (X (i+1)))^4 := by
  have pi := h.1 i (by omega)
  have pj := h.1 (i+1) l
  have g : 3^1 * X i + 1 = 2^(T (i+1)-T i) * X (i+1) := (h.2 i l).2
  have b := Diophantine.powers_supported abc (rad_pos S _ pi) (rad_pos S _ pj)
    (cov i (by omega)) (cov (i+1) l) pi (by decide : 0 < 1) g
  let R := rad S (X i) * rad S (X (i+1))
  rw [Nat.pow_one,← g,Nat.pow_one,Nat.mul_one,Nat.mul_assoc 6,
    Nat.mul_pow,show (6:Nat)^(1+1) = 36 by decide] at b
  have r : X i ≤ B * (36 * R^2) := Nat.le_trans (by omega) b
  have w := (growth h (Nat.le_of_lt l) (Nat.le_refl _)).1
  have y : X n ≤ 36*B*2^n * R^2 := by
    apply Nat.le_trans w
    apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n-i ≤ n by omega)) r)
    exact Nat.le_of_eq (by ac_rfl)
  have a := Nat.pow_le_pow_left y 2
  rw [Nat.mul_pow,← Nat.pow_mul] at a
  apply Nat.le_of_mul_le_mul_left _ (h.1 n (Nat.le_refl _))
  rw [← Nat.pow_two]
  exact Nat.le_trans a (Nat.mul_le_mul_right _ cost)

theorem lower (abc : Diophantine.ABC 1 B) (h : Chain X T n)
    (cov : ∀ i, i ≤ n → Covers S (X i)) (cost : (36*B*2^n)^2 ≤ X n) :
    X n ^ n ≤ mass (fun i => rad S (X i)) (n+1)^8 := by
  let R := fun i => rad S (X i)
  have aux (j : Nat) (l : j ≤ n) : X n ^ j * R j ^ 4 ≤ mass R (j+1)^8 := by
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.one_mul,next,show mass R 0 = 1 by rfl,Nat.one_mul]
      exact Nat.pow_le_pow_right (rad_pos S _ (h.1 0 l)) (by decide)
    | succ j ih =>
      have b : X n ≤ (R j * R (j+1))^4 := pair abc h cov cost l
      rw [Nat.mul_pow] at b
      rw [Nat.pow_succ,next R (j+1),Nat.mul_pow]
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
      rw [← Nat.mul_assoc (X n ^ j),Nat.mul_assoc _ (R (j+1)^4),← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  apply Nat.le_trans _ (aux n (Nat.le_refl _))
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (rad_pos S _ (h.1 n (Nat.le_refl _))))

theorem peak_count (abc : Diophantine.ABC 1 B) (h : Chain X T n)
    (peak : ∀ i, i ≤ n → X i ≤ X n) (hs : Simple S)
    (cov : ∀ i, i ≤ n → Covers S (X i))
    (big : 1 < X n) (wide : 9^n ≤ X n) (cost : (36*B*2^n)^2 ≤ X n) :
    n ≤ 16 * S.length := by
  have w := (growth h (Nat.zero_le n) (Nat.le_refl _)).2
  rw [Nat.sub_zero] at w
  have v := Nat.le_trans w (Nat.mul_le_mul_left _ (peak 0 (Nat.zero_le n)))
  have d := Nat.le_of_mul_le_mul_right v (h.1 n (Nat.le_refl _))
  rw [show (4:Nat) = 2^2 by decide,← Nat.pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at d
  have c := Nat.pow_le_pow_right (by decide : 0 < 3) d
  rw [Nat.pow_mul,show (3:Nat)^2 = 9 by decide] at c
  have a := Nat.le_trans (lower abc h cov cost) (Nat.pow_le_pow_left (upper h peak hs) 8)
  have z : 3^(T n-T 0) * X n ≤ X n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_trans c wide)
  have f := Nat.le_trans a (Nat.pow_le_pow_left (Nat.pow_le_pow_left z S.length) 8)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.pow_le_pow_iff_right big] at f
  omega


/-- A peak at the end of any sufficiently long prefix. -/
private theorem suffix_count (abc : Diophantine.ABC 1 B) (h : Chain X T j)
    (peak : ∀ i, i ≤ j → X i ≤ X j) (hs : Simple S)
    (cov : ∀ i, i ≤ j → Covers S (X i)) (nj : n ≤ j)
    (big : 1 < X j) (wide : 9^n ≤ X j) (cost : (36*B*2^n)^2 ≤ X j) :
    n ≤ 16 * S.length := by
  let k := j-n
  have e : k+n = j := by unfold k; omega
  have g : Chain (fun i => X (k+i)) (fun i => T (k+i)) n := by
    refine ⟨fun i l => h.1 _ (by omega),?_⟩
    intro i l
    exact h.2 (k+i) (by omega)
  refine peak_count abc g ?_ hs ?_ ?_ ?_ ?_
  · intro i l
    exact show X (k+i) ≤ X (k+n) by
      rw [e]
      exact peak _ (by omega)
  · intro i l
    exact cov (k+i) (by omega)
  · exact show 1 < X (k+n) by rw [e]; exact big
  · exact show 9^n ≤ X (k+n) by rw [e]; exact wide
  · exact show (36*B*2^n)^2 ≤ X (k+n) by rw [e]; exact cost

/-- At a record far enough above the start, there is room for n jumps. -/
theorem record_count (abc : Diophantine.ABC 1 B) (h : Chain X T j)
    (peak : ∀ i, i ≤ j → X i ≤ X j) (hs : Simple S)
    (cov : ∀ i, i ≤ j → Covers S (X i))
    (start : 2^n * X 0 ≤ X j)
    (big : 1 < X j) (wide : 9^n ≤ X j) (cost : (36*B*2^n)^2 ≤ X j) :
    n ≤ 16 * S.length := by
  have b := (growth h (Nat.zero_le j) (Nat.le_refl _)).1
  rw [Nat.sub_zero] at b
  have a := Nat.le_of_mul_le_mul_right (Nat.le_trans start b) (h.1 0 (Nat.zero_le _))
  exact suffix_count abc h peak hs cov
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a) big wide cost

private theorem maximum (X : Nat → Nat) (k : Nat) :
    ∃ j, j ≤ k ∧ ∀ i, i ≤ k → X i ≤ X j := by
  induction k with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    intro i l
    rw [show i = 0 by omega]
    omega
  | succ k ih =>
    obtain ⟨j,l,b⟩ := ih
    rcases Nat.le_total (X j) (X (k+1)) with u | u
    · refine ⟨k+1,Nat.le_refl _,?_⟩
      intro i v
      rcases Nat.eq_or_lt_of_le v with e | e
      · rw [e]; omega
      exact Nat.le_trans (b i (by omega)) u
    refine ⟨j,by omega,?_⟩
    intro i v
    rcases Nat.eq_or_lt_of_le v with e | e
    · rw [e]; exact u
    exact b i (by omega)

/-- On an unbounded chain, some prefix forces any specified prime count. -/
theorem escape_count (abc : Diophantine.ABC 1 B) (h : ∀ k, Chain X T k)
    (esc : ∀ H, ∃ k, H ≤ X k) (n : Nat) :
    ∃ j, (∀ i, i ≤ j → X i ≤ X j) ∧
      ∀ S, Simple S → (∀ i, i ≤ j → Covers S (X i)) → n ≤ 16 * S.length := by
  obtain ⟨k,b⟩ := esc (2 + 9^n + (36*B*2^n)^2 + 2^n*X 0)
  obtain ⟨j,l,m⟩ := maximum X k
  have w := Nat.le_trans b (m k (Nat.le_refl _))
  have w1 := Nat.le_trans (Nat.le_add_left ..) w
  have w2 := Nat.le_trans (Nat.le_add_right ..) w
  have w3 := Nat.le_trans (Nat.le_add_left ..) w2
  have w4 := Nat.le_trans (Nat.le_add_right ..) w2
  have r : ∀ i, i ≤ j → X i ≤ X j := fun i v => m i (by omega)
  refine ⟨j,r,?_⟩
  intro S hs cov
  exact record_count abc (h j) r hs cov w1 (Nat.le_trans (Nat.le_add_right ..) w4) (Nat.le_trans (Nat.le_add_left ..) w4) w3

/-- Only the values in one period need support. The peak can be moved
forward by n periods even when n exceeds the period. -/
theorem cycle_count {t : Nat} (abc : Diophantine.ABC 1 B) (h : ∀ k, Chain X T k)
    (pt : 0 < t) (per : ∀ i, X (i+t) = X i)
    (_jt : j < t) (peak : ∀ i, i < t → X i ≤ X j) (hs : Simple S)
    (cov : ∀ i, i < t → Covers S (X i))
    (big : 1 < X j) (wide : 9^n ≤ X j) (cost : (36*B*2^n)^2 ≤ X j) :
    n ≤ 16 * S.length := by
  have lap (i k : Nat) : X (i+t*k) = X i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
  have red (i : Nat) : X i = X (i%t) := by
    have e := lap (i%t) (i/t)
    rw [Nat.mod_add_div] at e
    exact e
  have e := lap j n
  have r : ∀ i, i ≤ j+t*n → X i ≤ X (j+t*n) := by
    intro i _
    rw [e,red i]
    exact peak _ (Nat.mod_lt _ pt)
  have u : ∀ i, i ≤ j+t*n → Covers S (X i) := by
    intro i _
    rw [red i]
    exact cov _ (Nat.mod_lt _ pt)
  have v := Nat.mul_le_mul_right n (show 1 ≤ t by omega)
  rw [Nat.one_mul] at v
  exact suffix_count abc (h (j+t*n)) r hs u (by omega)
    (by rw [e]; exact big) (by rw [e]; exact wide) (by rw [e]; exact cost)


/-- A power of the entire prime product suffices. Factors missing from
the value can be cancelled because their gcd with it is one. -/
theorem covers_of_product {x : Nat} (hs : Simple S)
    (support : ∃ k, x ∣ S.prod ^ k) : Covers S x := by
  obtain ⟨k,d⟩ := support
  have aux (L : List Nat) (simple : Simple L) (a : Nat) (w : x ∣ a * L.prod ^ k) : x ∣ a * rad L x ^ k := by
    induction L generalizing a with
    | nil => exact w
    | cons p S ih =>
      have s : Simple S := fun q hq => simple q (List.mem_cons_of_mem _ hq)
      simp only [List.prod_cons,Nat.mul_pow,← Nat.mul_assoc] at w
      simp only [rad,List.map_cons,List.prod_cons,Nat.mul_pow,← Nat.mul_assoc]
      rcases simple p (by simp) _ (Nat.gcd_dvd_left p x) with e | e
      · rw [e,Nat.one_pow,Nat.mul_one]
        have c : Nat.Coprime x p := by
          unfold Nat.Coprime
          rw [Nat.gcd_comm]
          exact e
        rw [Nat.mul_comm a,Nat.mul_assoc] at w
        exact ih s a ((c.pow_right k).dvd_of_dvd_mul_left w)
      rw [e]
      exact ih s (a * p^k) w
  exact ⟨k,by simpa using aux S hs 1 (by simpa using d)⟩

end Collatz.PeakRadical
