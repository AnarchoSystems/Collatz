import Collatz.Normalized

/-! A1–A3 of QUEUE.md. Appending even bits to a primitive return keeps
the same start, changes b by a multiple of x M, and with a large
increment certifies the start as the unique minimum of each lap. -/
namespace Collatz.Pump
open Progressions Family

theorem trace_append {b x z : Nat} (u v : List Bool) :
    trace b x (u++v) z ↔ ∃ y, trace b x u y ∧ trace b y v z := by
  induction u generalizing x with
  | nil => simp [trace]
  | cons h u ih => simp only [List.cons_append,trace,ih,and_assoc,exists_and_left]

theorem count_append (u v : List Bool) : count (u++v) = count u+count v := by
  induction u with
  | nil => simp [count]
  | cons h u ih => simp [count,ih]; omega

/-- Bits of u see the later odd steps of v; bits of v shift by |u|. -/
theorem correction_append (u v : List Bool) :
    Family.correction (u++v) = 3^count v*Family.correction u+2^u.length*Family.correction v := by
  induction u with
  | nil => simp [Family.correction]
  | cons h u ih =>
    simp only [List.cons_append,Family.correction,ih,count_append,List.length_cons,Nat.pow_succ,
      Nat.pow_add]
    grind

/-- Rotating a return word gives a return at the intermediate point. -/
theorem rotate {b x : Nat} (u v : List Bool) (h : trace b x (u++v) x) :
    ∃ y, trace b x u y ∧ trace b y (v++u) y := by
  obtain ⟨y,p,q⟩ := (trace_append _ _).mp h
  exact ⟨y,p,(trace_append _ _).mpr ⟨x,q,p⟩⟩

theorem odd_correction (v : List Bool) : Family.correction (true::v)%2=1 := by
  have := odd_pow (count v)
  simp [Family.correction]; omega

/-! ### A1 with a supplied increment -/

theorem pump {b x M h j : Nat} (o : b%2=1) (v : List Bool)
    (r : trace b x (true::v) x)
    (e : 2^((true::v).length+j) = 2^(true::v).length+Family.correction (true::v)*M*h) :
    (b+x*M*h)%2=1 ∧ trace (b+x*M*h) x ((true::v) ++ List.replicate j false) x := by
  have a := affine_trace o _ r
  have ox : x%2=1 := by simpa using r.1
  have eq : 2^((true::v).length+j)*x = 3^count (true::v)*x+(b+x*M*h)*Family.correction (true::v) := by
    rw [e,Nat.add_mul,a]; grind
  have ob : (b+x*M*h)%2=1 := by
    have ev : (2^((true::v).length+j)*x)%2=0 := by
      rw [show (true::v).length+j=((true::v).length+j-1)+1 by simp; omega,Nat.pow_succ,
        Nat.mul_right_comm]
      exact Nat.mul_mod_left _ _
    have m : (2^((true::v).length+j)*x)%2 =
        (3^count (true::v)*x+(b+x*M*h)*Family.correction (true::v))%2 := by rw [eq]
    rw [ev,Nat.add_mod,Nat.mul_mod (3^_) x,odd_pow,ox,Nat.mul_mod (b+x*M*h)] at m
    rcases Nat.mod_two_eq_zero_or_one (b+x*M*h) with z|z
    · rw [z] at m; simp at m
    · exact z
  refine ⟨ob,realize ob _ _ _ ?_⟩
  rw [(zeros j _).1,(zeros j _).2,List.length_append,List.length_replicate]
  exact eq

theorem pump_coprime {b x M h : Nat} (c : x.Coprime b) : x.Coprime (b+x*M*h) := by
  unfold Nat.Coprime
  rw [show x*M*h=x*(M*h) by ac_rfl,Nat.gcd_add_mul_left_right]
  exact c

theorem pump_mod {b x M h : Nat} : (b+x*M*h)%M = b%M := by
  rw [show x*M*h=M*(x*h) by ac_rfl,Nat.add_mul_mod_self_left]

/-- Three cannot divide the new translation: it would divide the start. -/
theorem pump_three {b x : Nat} (o : b%2=1) (v : List Bool) (j : Nat)
    (c : x.Coprime b) (r : trace b x (true::v ++ List.replicate j false) x) : b%3≠0 := by
  intro z
  have a := affine_trace o _ r
  rw [(zeros j _).1,(zeros j _).2] at a
  have d3 : 3 ∣ 3^count (true::v)*x+b*Family.correction (true::v) := by
    refine Nat.dvd_add ?_ (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero z) _)
    exact Nat.dvd_mul_right_of_dvd (by simpa using Nat.pow_dvd_pow 3 (show 1 ≤ count (true::v) by simp [count])) _
  rw [← a] at d3
  have u : (3:Nat).Coprime (2^(true::v ++ List.replicate j false).length) :=
    Nat.Coprime.pow_right _ (by decide)
  have dx := u.dvd_of_dvd_mul_left d3
  have := Nat.dvd_gcd dx (Nat.dvd_of_mod_eq_zero z)
  rw [c] at this
  omega

/-! ### A1: arbitrarily large increments exist -/

theorem strip2 (n : Nat) (p : 0<n) : ∃ e m, n=2^e*m ∧ m%2=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with z|z
    · obtain ⟨e,m,h,o⟩ := ih (n/2) (by omega) (by omega)
      exact ⟨e+1,m,by rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 2 m,← Nat.mul_assoc,← h]; omega,o⟩
    · exact ⟨0,n,by simp,z⟩

private theorem multiple {q u : Nat} (h : EqMod q u 1) (k : Nat) :
    EqMod q (u^k) 1 := by
  induction k with
  | zero => exact EqMod.refl _
  | succ k ih => rw [Nat.pow_succ]; simpa using ih.mul h

theorem increment (C M t N : Nat) (oc : C%2=1) (pm : 0<M) (le : M ≤ 2^t) :
    ∃ j h, N<j ∧ N<h ∧ 2^(t+j) = 2^t+C*M*h := by
  obtain ⟨e,m,hm,om⟩ := strip2 M pm
  have pm' : 0<m := by omega
  have et : e ≤ t := by
    have : 2^e ≤ 2^t := Nat.le_trans (by rw [hm]; exact Nat.le_mul_of_pos_right _ pm') le
    exact (Nat.pow_le_pow_iff_right (by decide)).mp this
  have pc : 0<C := by omega
  have ocm : (C*m)%2=1 := by rw [Nat.mul_mod,oc,om]
  obtain ⟨p,pp,hp⟩ := period (C*m) 2 (Nat.mul_pos pc pm') (unit2 ocm)
  let K := C*M*(N+1)+N+1
  let j := p*K
  have Kj : K ≤ j := Nat.le_mul_of_pos_left _ pp
  have mj : EqMod (C*m) (2^j) 1 := by
    unfold j; rw [Nat.pow_mul]; exact multiple hp K
  have pos : 1 ≤ 2^j := Nat.one_le_two_pow
  obtain ⟨k,hk⟩ := (EqMod.diff pos).mp mj
  refine ⟨j,2^(t-e)*k,by omega,?_,?_⟩
  · have big : j < 2^j := Nat.lt_two_pow_self
    have s : C*M*(2^(t-e)*k) = 2^t*(2^j-1) := by
      rw [hk,hm,show t=e+(t-e) by omega,Nat.pow_add]; simp only [Nat.add_sub_cancel_left]; grind
    have l : 2^j-1 ≤ 2^t*(2^j-1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
    apply Nat.lt_of_not_ge; intro no
    have := Nat.mul_le_mul_left (C*M) no
    have : 0 < C*M := Nat.mul_pos pc pm
    have : C*M*(N+1) = C*M*N + C*M := by rw [Nat.mul_succ]
    omega
  · rw [Nat.pow_add]
    have : 2^j = 1+C*m*k := by omega
    rw [this,hm,show t=e+(t-e) by omega,Nat.pow_add]
    simp only [Nat.add_sub_cancel_left]; grind

/-! ### A2: the start is the unique minimum of each lap -/

theorem run_succ (b y i : Nat) : runB b y (i+1) = stepB b (runB b y i) := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => exact ih _

theorem run_add (b x m n : Nat) : runB b x (m+n) = runB b (runB b x m) n := by
  induction m generalizing x with
  | zero => simp [runB]
  | succ m ih => rw [show m+1+n=(m+n)+1 by omega]; exact ih _

theorem decay (b y i : Nat) : y ≤ 2^i*runB b y i := by
  induction i with
  | zero => simp [runB]
  | succ i ih =>
    rw [run_succ,Nat.pow_succ,Nat.mul_assoc]
    have : runB b y i ≤ 2*stepB b (runB b y i) := by unfold stepB; split <;> omega
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ this)

theorem halves (b y n i : Nat) (le : i ≤ n) : runB b (2^n*y) i = 2^(n-i)*y := by
  induction i generalizing n with
  | zero => simp [runB]
  | succ i ih =>
    obtain ⟨n,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    have s : stepB b (2^(n+1)*y) = 2^n*y := by
      unfold stepB; rw [Nat.pow_succ]
      simp [show 2^n*2*y%2=0 by rw [Nat.mul_assoc,Nat.mul_comm,Nat.mul_assoc]; simp]
      rw [Nat.mul_assoc,Nat.mul_comm 2,← Nat.mul_assoc]; simp
    change runB b (stepB b _) i = _
    rw [s,ih n (by omega)]; congr 2; omega

/-- Repeating a lap: the orbit is periodic with period T. -/
theorem laps {b x T : Nat} (r : runB b x T = x) (q k : Nat) :
    runB b x (q*T+k) = runB b x k := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,show q*T+T+k=T+(q*T+k) by omega,run_add,r,ih]

/-- A2. If the increment makes the new translation exceed 2^t x, every
other position of the lap is strictly above x. -/
theorem certificate {b x M h j : Nat} (o : b%2=1) (v : List Bool)
    (r : trace b x (true::v) x)
    (e : 2^((true::v).length+j) = 2^(true::v).length+Family.correction (true::v)*M*h)
    (big : 2^(true::v).length*x < b+x*M*h) :
    runB (b+x*M*h) x ((true::v).length+j) = x ∧
      ∀ k, 0<k → k<(true::v).length+j → x<runB (b+x*M*h) x k := by
  obtain ⟨ob,tr⟩ := pump o v r e
  have ox : x%2=1 := by simpa using r.1
  have full := returns _ tr
  rw [List.length_append,List.length_replicate] at full
  refine ⟨full,?_⟩
  -- the prefix ends at 2^j x
  have mid : runB (b+x*M*h) x (true::v).length = 2^j*x := by
    obtain ⟨y,p,q⟩ := (trace_append _ _).mp tr
    have q' := affine_trace ob _ q
    have z := zeros j []
    simp only [List.nil_append] at z
    rw [z.1,z.2,List.length_replicate] at q'
    simp [count,Family.correction] at q'
    rw [returns _ p]; omega
  intro k pk lk
  by_cases kt : k ≤ (true::v).length
  · obtain ⟨i,rfl⟩ : ∃ i, k=1+i := ⟨k-1,by omega⟩
    rw [run_add]
    have s1 : 2*runB (b+x*M*h) x 1 = 3*x+(b+x*M*h) := by
      change 2*stepB (b+x*M*h) x = _; unfold stepB; rw [ox]; simp; omega
    have d := decay (b+x*M*h) (runB (b+x*M*h) x 1) i
    have tt : 2^(true::v).length = 2*2^((true::v).length-1) := by
      rw [← Nat.pow_succ']; congr 1
    have l1 : 2^((true::v).length-1)*x < runB (b+x*M*h) x 1 := by
      have : 2^(true::v).length*x < 2*runB (b+x*M*h) x 1 := by rw [s1]; omega
      rw [tt,Nat.mul_assoc] at this; omega
    have l2 : 2^i*x ≤ 2^((true::v).length-1)*x :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    exact Nat.lt_of_mul_lt_mul_left (a:=2^i) (by omega)
  · obtain ⟨i,rfl⟩ : ∃ i, k=(true::v).length+i := ⟨k-(true::v).length,by omega⟩
    rw [run_add,mid,halves _ _ _ _ (by omega)]
    have : 2 ≤ 2^(j-i) := by
      have := Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤j-i by omega); simpa using this
    have : 0<x := by omega
    have := Nat.mul_le_mul_right x ‹2 ≤ 2^(j-i)›
    omega

/-- The minimum occurs exactly at multiples of the period. -/
theorem minimum {b x T : Nat} (pT : 0<T) (r : runB b x T = x)
    (above : ∀ k, 0<k → k<T → x<runB b x k) :
    (∀ k, x ≤ runB b x k) ∧ ∀ k, runB b x k = x ↔ T ∣ k := by
  have split (k : Nat) : runB b x k = runB b x (k%T) := by
    conv => lhs; rw [← Nat.div_add_mod k T,Nat.mul_comm]
    exact laps r _ _
  constructor
  · intro k
    rw [split]
    by_cases z : k%T=0
    · rw [z]; exact Nat.le_refl _
    · exact Nat.le_of_lt (above _ (by omega) (Nat.mod_lt _ pT))
  · intro k
    rw [split,Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro h
      apply Classical.byContradiction; intro z
      have := above _ (by omega) (Nat.mod_lt k pT); omega
    · intro z; rw [z]; rfl

/-! ### A3: two insertions give b ≡ 1 mod M with a high primitive cycle -/

def alt : Nat → List Bool
  | 0 => []
  | k+1 => true::false::alt k

theorem alt_length (k : Nat) : (alt k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alt,ih]; omega

theorem alt_trace (k : Nat) : trace 1 1 (alt k) 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨rfl,rfl,ih⟩

/-- A3. For every modulus M and cutoff L there is a translation b ≡ 1 mod M,
coprime to 6, with a primitive cycle whose minimum x exceeds L, occurring
exactly at multiples of the least period T. -/
theorem two_insertions (M L : Nat) (pm : 0<M) :
    ∃ b x T, L<x ∧ x<b ∧ b%M=1%M ∧ b%2=1 ∧ b%3≠0 ∧ x.Coprime b ∧ 0<T ∧
      runB b x T = x ∧ (∀ k, x ≤ runB b x k) ∧ (∀ k, runB b x k = x ↔ T ∣ k) := by
  -- first insertion on the doubled trivial cycle
  let v0 := false::true::false::alt M
  have s0 : trace 1 1 (true::v0) 1 := alt_trace (M+2)
  have le0 : M ≤ 2^(true::v0).length := by
    have : (true::v0).length = 2*M+4 := by simp [v0,alt_length]
    rw [this]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨j1,h1,_,lh1,e1⟩ := increment _ M _ (4*L) (odd_correction v0) pm le0
  obtain ⟨o1,t1⟩ := pump (by decide) v0 s0 e1
  obtain ⟨b1,hb1⟩ : ∃ b1, b1 = 1+1*M*h1 := ⟨_,rfl⟩
  rw [← hb1] at o1 t1
  simp only [Nat.one_mul] at hb1
  have c1 : (1:Nat).Coprime b1 := Nat.coprime_one_left _
  have m1 : b1%3≠0 := pump_three o1 v0 j1 c1 t1
  -- rotate by the two steps 1 → 2 → 1
  have split : true::v0 ++ List.replicate j1 false =
      [true,false] ++ (true::((false::alt M ++ List.replicate j1 false))) := by simp [v0]
  rw [split] at t1
  obtain ⟨x,p,q⟩ := (trace_append _ _).mp t1
  have ax := affine_trace o1 _ p
  simp [count,Family.correction] at ax
  let v1 := (false::alt M ++ List.replicate j1 false) ++ [true,false]
  have rot : trace b1 x (true::v1) x := by
    rw [show true::v1 = (true::(false::alt M ++ List.replicate j1 false)) ++ [true,false] by simp [v1]]
    exact (trace_append _ _).mpr ⟨1,q,p⟩
  have lx : L<x := by have : 4*L < b1 := by rw [hb1]; have := Nat.le_mul_of_pos_left h1 pm; omega
                      omega
  have cx : x.Coprime b1 := by
    have d1 : x.gcd b1 ∣ 3 := by
      have := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left x b1) 4) (Nat.gcd_dvd_right x b1)
      rwa [show 4*x-b1=3 by omega] at this
    have d2 := Nat.dvd_gcd d1 (Nat.gcd_dvd_right x b1)
    have : (3:Nat).gcd b1 = 1 := (unit3 m1).symm
    rw [this] at d2
    exact Nat.eq_one_of_dvd_one d2
  -- second insertion certifies the minimum
  have le1 : M ≤ 2^(true::v1).length := by
    have : (true::v1).length = 2*M+j1+4 := by simp [v1,alt_length]; omega
    rw [this]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨j2,h2,lj2,lh2,e2⟩ := increment _ M _ (2^(true::v1).length) (odd_correction v1) pm le1
  have big : 2^(true::v1).length*x < b1+x*M*h2 := by
    have : x*h2 ≤ x*M*h2 := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ pm)
    have : x*2^(true::v1).length < x*h2 := Nat.mul_lt_mul_of_pos_left lh2 (by omega)
    rw [Nat.mul_comm]; omega
  obtain ⟨ret,above⟩ := certificate o1 v1 rot e2 big
  obtain ⟨o2,t2⟩ := pump o1 v1 rot e2
  have pT : 0<(true::v1).length+j2 := by simp only [List.length_cons]; omega
  obtain ⟨low,exact⟩ := minimum pT ret above
  refine ⟨b1+x*M*h2,x,_,lx,?_,?_,o2,pump_three o2 v1 j2 (pump_coprime cx) ?_,
    pump_coprime cx,pT,ret,low,exact⟩
  · have := Nat.le_mul_of_pos_left (x*M*h2) (show 0<1 by decide)
    have : x ≤ x*M*h2 := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos pm (by omega))
    have : 0<b1 := by omega
    omega
  · rw [pump_mod]; rw [hb1,Nat.add_mul_mod_self_left]
  · exact t2

end Collatz.Pump
