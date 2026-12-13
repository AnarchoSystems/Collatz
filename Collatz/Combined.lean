import Collatz.PairSums

/-! A5 of QUEUE.md in Lean, conditional on the counting estimate of
sections 3–4 of A5.md, which is the hypothesis `Sieve`. Everything else
(section 1 arithmetic, the window for 2^t/3^a, word assembly, primitivity
and the floor above L b) is proved here. -/
namespace Collatz.Combined
open Progressions Family Windows PairSums

/-- The analytic input. For long words, every denominator D < 2^t coprime
to 6 and divisible by g, every prefix of length t/8 and every split of the
remaining ones and zeros admit pair choices making the correction a
multiple of g whose cofactor is prime to D/g. A5.md sections 3–4 give a
paper proof with at least 2^(t/8)/(3g(t+1)) such choices. -/
def Sieve (g : Nat) : Prop :=
  ∃ T, ∀ t D (p : List Bool) (o z : Nat), T ≤ t → p.length = t/8 →
    p.length+2*(t/8)+o+z = t → D < 2^t → D.Coprime 6 → g ∣ D →
    ∃ w : List Bool, w.length = t/8 ∧ g ∣ Family.correction (word p w o z) ∧
      (Family.correction (word p w o z)/g).Coprime (D/g)

theorem multiple {q u : Nat} (h : EqMod q u 1) (k : Nat) : EqMod q (u^k) 1 := by
  induction k with
  | zero => exact EqMod.refl _
  | succ k ih => rw [Nat.pow_succ]; simpa using ih.mul h

theorem period_mul {q u P : Nat} (h : EqMod q (u^P) 1) (c : Nat) : EqMod q (u^(P*c)) 1 := by
  rw [Nat.pow_mul]; exact multiple h c

theorem combine {q₁ q₂ x y : Nat} (c : q₁.Coprime q₂) (e₁ : EqMod q₁ x y) (e₂ : EqMod q₂ x y) :
    EqMod (q₁*q₂) x y := by
  rcases Nat.le_total y x with l|l
  · exact (EqMod.diff l).mpr (c.mul_dvd_of_dvd_of_dvd ((EqMod.diff l).mp e₁) ((EqMod.diff l).mp e₂))
  · exact ((EqMod.diff l).mpr (c.mul_dvd_of_dvd_of_dvd ((EqMod.diff l).mp e₁.symm)
      ((EqMod.diff l).mp e₂.symm))).symm

theorem coprime6 {n : Nat} (o : n%2=1) (m : n%3≠0) : n.Coprime 6 :=
  Nat.Coprime.mul_right (unit2 o) (unit3 m)

/-- A representative of r mod M coprime to 6. -/
theorem unit_lift (M r : Nat) (c : r.Coprime M) : ∃ h, h%M = r%M ∧ h%2=1 ∧ h%3≠0 := by
  have dec : ∀ a, a < 6 → ∀ b, b < 6 → (b%2=0 → a%2=1) → (b%3=0 → a%3≠0) →
      (List.range 6).any (fun s => (a+b*s)%2==1 && (a+b*s)%3!=0) = true := by decide
  have key : ∀ a, a < 6 → ∀ b, b < 6 → (b%2=0 → a%2=1) → (b%3=0 → a%3≠0) →
      ∃ s, s < 6 ∧ (a+b*s)%2=1 ∧ (a+b*s)%3≠0 := by
    intro a la b lb u v
    obtain ⟨s,ms,hs⟩ := List.any_eq_true.mp (dec a la b lb u v)
    simp at ms hs
    exact ⟨s,ms,hs⟩
  have c2 : M%2=0 → r%2=1 := by
    intro z
    apply Classical.byContradiction; intro w
    have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show r%2=0 by omega)) (Nat.dvd_of_mod_eq_zero z)
    rw [c] at d; omega
  have c3 : M%3=0 → r%3≠0 := by
    intro z w
    have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero w) (Nat.dvd_of_mod_eq_zero z)
    rw [c] at d; omega
  obtain ⟨s,ls,h1,h2⟩ := key (r%6) (Nat.mod_lt _ (by decide)) (M%6) (Nat.mod_lt _ (by decide))
    (fun z => by have := c2 (by omega); omega) (fun z => by have := c3 (by omega); omega)
  refine ⟨r+M*s,Nat.add_mul_mod_self_left _ _ _,?_,?_⟩ <;>
  · match s, ls with
    | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => omega

theorem period_dvd {q u p e : Nat} (h : EqMod q (u^p) 1) (d : p ∣ e) : EqMod q (u^e) 1 := by
  obtain ⟨c,rfl⟩ := d; exact period_mul h c

theorem zero_mod {q e : Nat} {base : Nat} (d : q ∣ base^e) :
    EqMod q (base^e) 0 := by
  unfold EqMod; rw [Nat.mod_eq_zero_of_dvd d,Nat.zero_mod]

/-- Section 1 of A5.md. For every t = 2k+PI and a = k+PJ the translation
b = (2^t−3^a)/g lies in the class of r modulo M. -/
theorem setup (M r : Nat) (pm : 0<M) (cr : r.Coprime M) :
    ∃ k g P G : Nat, 1 ≤ k ∧ 0 < g ∧ g.Coprime 6 ∧ 0 < P ∧ G+3^k = 2^(2*k) ∧
      ∀ I J D, 2^(2*k+P*I) = 3^(k+P*J)+D → g ∣ D ∧ (D/g)%M = r%M := by
  obtain ⟨h,hr,h2,h3⟩ := unit_lift M r cr
  obtain ⟨u,m',hm,om⟩ := Pump.strip2 M pm
  have pm' : 0<m' := by omega
  obtain ⟨v,m,m3,hm'⟩ := strip3 m' pm'
  have mo : m%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one m with z|z
    · have : m'%2=0 := by rw [hm',Nat.mul_mod,z]; simp
      omega
    · exact z
  have ch := coprime6 h2 h3
  have ch2 : h.Coprime 2 := unit2 h2
  obtain ⟨p4,pp4,e4⟩ := period h 4 (by omega) (by simpa using ch2.pow_right 2)
  obtain ⟨p3,pp3,e3⟩ := period h 3 (by omega) (unit3 h3)
  let k := p4*(p3*(u+v+1))
  have k1 : 1 ≤ k := Nat.mul_pos pp4 (Nat.mul_pos pp3 (by omega))
  have kuv : u+v+1 ≤ k := by
    have := Nat.le_mul_of_pos_left (u+v+1) (Nat.mul_pos pp4 pp3)
    unfold k; rw [← Nat.mul_assoc]; exact this
  have E4 : EqMod h (4^k) 1 := period_mul e4 _
  have E3 : EqMod h (3^k) 1 := period_dvd e3 ⟨p4*(u+v+1),by unfold k; ac_rfl⟩
  have lt : 3^k < 4^k := Nat.pow_lt_pow_left (by decide) (by omega)
  have four : 4^k = 2^(2*k) := by rw [Nat.pow_mul 2 2 k]
  let G := 4^k-3^k
  have eG : G+3^k = 2^(2*k) := by unfold G; omega
  have hG : h ∣ G := by
    have a : EqMod h (G+3^k) (0+3^k) := by
      rw [show G+3^k = 4^k by unfold G; omega,Nat.zero_add]; exact E4.trans E3.symm
    have := a.cancelAdd
    exact Nat.dvd_of_mod_eq_zero (by unfold EqMod at this; simpa using this)
  have Go : G%2=1 := by
    have : 2^(2*k)%2=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by simp) (Nat.pow_dvd_pow 2 (by omega : 1 ≤ 2*k)))
    have := odd_pow k
    omega
  have G3 : G%3=1 := by
    have a : EqMod 3 (4^k) 1 := multiple (by unfold EqMod; decide) k
    have b : 3^k%3=0 := Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 3 k1)
    unfold EqMod at a
    have : G+3^k=4^k := by unfold G; omega
    omega
  let g := G/h
  have gh : g*h = G := Nat.div_mul_cancel hG
  have gdG : g ∣ G := ⟨h,gh.symm⟩
  have gpos : 0<g := by
    apply Nat.pos_of_ne_zero; intro z; rw [z] at gh; omega
  have cg : g.Coprime 6 := Nat.Coprime.coprime_dvd_left gdG (coprime6 Go (by omega))
  have cg2 : g.Coprime 2 := Nat.Coprime.coprime_dvd_right (by decide) cg
  have cg3 : g.Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide) cg
  have q2 : (g*m).Coprime 2 := (Nat.Coprime.mul_right cg2.symm (unit2 mo).symm).symm
  have q3 : (g*m).Coprime 3 := (Nat.Coprime.mul_right cg3.symm (unit3 m3).symm).symm
  have qpos : 0 < g*m := Nat.mul_pos gpos (by omega)
  obtain ⟨a1,pa1,f1⟩ := period (g*m) 2 qpos q2
  obtain ⟨a2,pa2,f2⟩ := period (g*m) 3 qpos q3
  obtain ⟨a3,pa3,f3⟩ := period (3^v) 2 (Nat.pow_pos (by decide)) (Nat.Coprime.pow_left v (by decide))
  obtain ⟨a4,pa4,f4⟩ := period (2^u) 3 (Nat.pow_pos (by decide)) (Nat.Coprime.pow_left u (by decide))
  let P := a1*a2*a3*a4
  have pP : 0<P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pa1 pa2) pa3) pa4
  refine ⟨k,g,P,G,k1,gpos,cg,pP,eG,?_⟩
  intro I J D e
  let t := 2*k+P*I
  let a := k+P*J
  have T1 : EqMod (g*m) (2^(P*I)) 1 := period_dvd f1 ⟨a2*a3*a4*I,by unfold P; ac_rfl⟩
  have T2 : EqMod (g*m) (3^(P*J)) 1 := period_dvd f2 ⟨a1*a3*a4*J,by unfold P; ac_rfl⟩
  have T3 : EqMod (3^v) (2^(P*I)) 1 := period_dvd f3 ⟨a1*a2*a4*I,by unfold P; ac_rfl⟩
  have T4 : EqMod (2^u) (3^(P*J)) 1 := period_dvd f4 ⟨a1*a2*a3*J,by unfold P; ac_rfl⟩
  have s2 : 2^t = 2^(2*k)*2^(P*I) := Nat.pow_add ..
  have s3 : 3^a = 3^k*3^(P*J) := Nat.pow_add ..
  -- the two sides X = 2^t+3^k and Y = 3^a+2^(2k)
  have A : EqMod (g*m) (2^t+3^k) (3^a+2^(2*k)) := by
    have x : EqMod (g*m) (2^t+3^k) (2^(2*k)*1+3^k) := by
      rw [s2]; exact ((EqMod.refl _).mul T1).add (EqMod.refl _)
    have y : EqMod (g*m) (3^a+2^(2*k)) (3^k*1+2^(2*k)) := by
      rw [s3]; exact ((EqMod.refl _).mul T2).add (EqMod.refl _)
    refine x.trans (Eq.trans ?_ y.symm)
    rw [Nat.mul_one,Nat.mul_one,Nat.add_comm]
  have B : EqMod (2^u) (2^t+3^k) (3^a+2^(2*k)) := by
    have z1 : EqMod (2^u) (2^t) 0 := zero_mod (Nat.pow_dvd_pow 2 (by omega))
    have z2 : EqMod (2^u) (2^(2*k)) 0 := zero_mod (Nat.pow_dvd_pow 2 (by omega))
    have y3 : EqMod (2^u) (3^a) (3^k*1) := by rw [s3]; exact (EqMod.refl _).mul T4
    have x : EqMod (2^u) (2^t+3^k) (0+3^k) := z1.add (EqMod.refl _)
    have y : EqMod (2^u) (3^a+2^(2*k)) (3^k*1+0) := y3.add z2
    refine x.trans (Eq.trans ?_ y.symm)
    rw [Nat.mul_one,Nat.add_zero,Nat.zero_add]
  have C : EqMod (3^v) (2^t+3^k) (3^a+2^(2*k)) := by
    have z1 : EqMod (3^v) (3^a) 0 := zero_mod (Nat.pow_dvd_pow 3 (by omega))
    have z2 : EqMod (3^v) (3^k) 0 := zero_mod (Nat.pow_dvd_pow 3 (by omega))
    have x2 : EqMod (3^v) (2^t) (2^(2*k)*1) := by rw [s2]; exact (EqMod.refl _).mul T3
    have x : EqMod (3^v) (2^t+3^k) (2^(2*k)*1+0) := x2.add z2
    have y : EqMod (3^v) (3^a+2^(2*k)) (0+2^(2*k)) := z1.add (EqMod.refl _)
    refine x.trans (Eq.trans ?_ y.symm)
    rw [Nat.mul_one,Nat.add_zero,Nat.zero_add]
  have c23 : (2^u).Coprime (3^v) := Nat.Coprime.pow u v (by decide)
  have cq : (g*m).Coprime (2^u*3^v) := Nat.Coprime.mul_right (q2.pow_right u) (q3.pow_right v)
  have all := combine cq A (combine c23 B C)
  have gM : g*m*(2^u*3^v) = g*M := by rw [hm,hm']; ac_rfl
  rw [gM] at all
  have DG : EqMod (g*M) D G := by
    have : EqMod (g*M) (D+(3^a+3^k)) (G+(3^a+3^k)) := by
      have l : D+(3^a+3^k) = 2^t+3^k := by
        change D+(3^(k+P*J)+3^k) = 2^(2*k+P*I)+3^k; rw [e]; omega
      have r : G+(3^a+3^k) = 3^a+2^(2*k) := by omega
      rw [l,r]; exact all
    exact this.cancelAdd
  have gD : g ∣ D := by
    have := DG.weaken (Nat.dvd_mul_right g M)
    unfold EqMod at this
    rw [Nat.mod_eq_zero_of_dvd gdG] at this
    exact Nat.dvd_of_mod_eq_zero this
  refine ⟨gD,?_⟩
  have eb : g*(D/g) = D := Nat.mul_div_cancel' gD
  rw [← eb,← gh,Nat.mul_comm (G/h) h] at DG
  unfold EqMod at DG
  rw [Nat.mul_mod_mul_left,show h*(G/h) = g*h by rw [Nat.mul_comm],Nat.mul_mod_mul_left] at DG
  rw [← hr]
  exact Nat.eq_of_mul_eq_mul_left gpos DG

/-- Multiplying by X/Y > 1 from below one crosses one within a factor X/Y. -/
theorem climb (P₀ Q₀ X Y : Nat) (py : 0<Y) (xy : Y<X) (st : P₀<Q₀) (pp : 0<P₀) :
    ∃ s, Q₀*Y^s ≤ P₀*X^s ∧ P₀*X^s*Y < Q₀*Y^s*X := by
  have grow (s : Nat) : Y^s*(Y+s) ≤ Y*X^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      have yx : Y^s ≤ X^s := Nat.pow_le_pow_left (Nat.le_of_lt xy) s
      have a := Nat.mul_le_mul_left Y ih
      have b : Y*X^s*(Y+1) ≤ Y*X^s*X := Nat.mul_le_mul_left _ xy
      rw [Nat.pow_succ,Nat.pow_succ]
      have e1 : Y^s*Y*(Y+(s+1)) = Y*(Y^s*(Y+s)) + Y*Y^s := by grind
      have e2 : Y*X^s*(Y+1) = Y*(Y*X^s) + Y*X^s := by grind
      have e3 : Y*Y^s ≤ Y*X^s := Nat.mul_le_mul_left _ yx
      have e4 : Y*(X^s*X) = Y*X^s*X := by grind
      omega
  have reach : Q₀*Y^(Q₀*Y) ≤ P₀*X^(Q₀*Y) := by
    have g := Nat.mul_le_mul_left P₀ (grow (Q₀*Y))
    have l : Q₀*Y ≤ P₀*(Y+Q₀*Y) := by
      have := Nat.le_mul_of_pos_left (Y+Q₀*Y) pp; omega
    have := Nat.mul_le_mul_right (Y^(Q₀*Y)) l
    refine Nat.le_of_mul_le_mul_right ?_ py
    calc Q₀*Y^(Q₀*Y)*Y = Q₀*Y*Y^(Q₀*Y) := by ac_rfl
      _ ≤ P₀*(Y+Q₀*Y)*Y^(Q₀*Y) := this
      _ = P₀*(Y^(Q₀*Y)*(Y+Q₀*Y)) := by ac_rfl
      _ ≤ P₀*(Y*X^(Q₀*Y)) := g
      _ = P₀*X^(Q₀*Y)*Y := by ac_rfl
  suffices ∀ s, Q₀*Y^s ≤ P₀*X^s → ∃ s, Q₀*Y^s ≤ P₀*X^s ∧ P₀*X^s*Y < Q₀*Y^s*X from this _ reach
  intro s
  induction s with
  | zero => simp; omega
  | succ s ih =>
    intro h
    by_cases q : Q₀*Y^s ≤ P₀*X^s
    · exact ih q
    refine ⟨s+1,h,?_⟩
    have := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge q) (Nat.mul_pos (show 0<X by omega) py)
    rw [Nat.pow_succ,Nat.pow_succ]
    calc P₀*(X^s*X)*Y = P₀*X^s*(X*Y) := by ac_rfl
      _ < Q₀*Y^s*(X*Y) := this
      _ = Q₀*(Y^s*Y)*X := by ac_rfl

/-- The ratio window of A5.md section 1 along t = 2k+PI, a = k+PJ. -/
theorem window (c k P N : Nat) (pc : 0<c) (pk : 1≤k) (pP : 0<P) :
    ∃ I J, N ≤ J ∧ (3*c+1)*3^(k+P*J) ≤ 3*c*2^(2*k+P*I) ∧
      c*2^(2*k+P*I) ≤ (c+1)*3^(k+P*J) := by
  let K := 3*c
  have pK : 0<K := by unfold K; omega
  obtain ⟨e,j,lt,cl⟩ := ratio (2*K*P)
  have rc := NearReturn.repeat_close pK pP cl
  unfold Close at rc
  let X := (2^e)^P
  let Y := (3^j)^P
  have xy : Y < X := Nat.pow_lt_pow_left lt (by omega)
  have py : 0 < Y := Nat.pow_pos (Nat.pow_pos (by decide))
  let J₀ := N+k
  have st : K*2^(2*k) < (K+1)*(3^k*3^(P*J₀)) := by
    have a : 2^(2*k) < 3^k*3^k := by
      rw [Nat.pow_mul,← Nat.mul_pow]; exact Nat.pow_lt_pow_left (by decide) (by omega)
    have b : 3^k ≤ 3^(P*J₀) := Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (by omega : k ≤ J₀) (Nat.le_mul_of_pos_left _ pP))
    have := Nat.mul_le_mul_left (3^k) b
    have := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le a this) pK
    have := Nat.le_mul_of_pos_left (3^k*3^(P*J₀)) (show 0<1 by decide)
    rw [Nat.add_mul]; omega
  obtain ⟨s,h1,h2⟩ := climb _ _ X Y py xy st (Nat.mul_pos pK (Nat.pow_pos (by decide)))
  refine ⟨e*s,J₀+j*s,by omega,?_⟩
  have et : 2^(2*k+P*(e*s)) = 2^(2*k)*X^s := by
    unfold X; rw [Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul]; congr 2; ac_rfl
  have ea : 3^(k+P*(J₀+j*s)) = 3^k*3^(P*J₀)*Y^s := by
    unfold Y; rw [Nat.mul_add,Nat.pow_add,Nat.pow_add,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_assoc]
    congr 3; ac_rfl
  rw [et,ea]
  generalize hA : 2^(2*k)*X^s = A
  generalize hB : 3^k*3^(P*J₀)*Y^s = B
  have h1' : (K+1)*B ≤ K*A := by rw [← hA,← hB]; grind
  have h2' : K*A*Y < (K+1)*B*X := by rw [← hA,← hB]; grind
  refine ⟨h1',?_⟩
  -- K² A < (K+1)² B, then K = 3c gives c A ≤ (c+1) B
  have m1 := Nat.mul_lt_mul_of_pos_left h2' pK
  have m2 := Nat.mul_le_mul_left ((K+1)*B) rc
  have sq : K*K*A < (K+1)*(K+1)*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    calc K*K*A*Y = K*(K*A*Y) := by ac_rfl
      _ < K*((K+1)*B*X) := m1
      _ = (K+1)*B*(K*X) := by ac_rfl
      _ ≤ (K+1)*B*((K+1)*Y) := m2
      _ = (K+1)*(K+1)*B*Y := by ac_rfl
  apply Nat.le_of_not_gt; intro no
  have n2 := Nat.mul_le_mul_left c (show (c+1)*B+1 ≤ c*A by omega)
  have e1 : K*K*A = 9*(c*(c*A)) := by unfold K; grind
  have e2 : (K+1)*(K+1)*B = 9*(c*(c*B))+6*(c*B)+B := by unfold K; grind
  have e3 : c*((c+1)*B+1) = c*(c*B)+c*B+c := by grind
  have e4 : B ≤ c*B := Nat.le_mul_of_pos_left B pc
  omega

theorem count_le (p : List Bool) : count p ≤ p.length := by
  induction p with
  | nil => simp [count]
  | cons h p ih => cases h <;> simp [count] <;> omega

/-- Actual scale of the factory. In particular a cannot be chosen
outside the available weight range to make a counting theorem vacuous. -/
structure Scale (L g t a b : Nat) : Prop where
  low : t ≤ 2*a
  high : 4*a ≤ 3*t
  gap : 2^t = 3^a + g*b
  left : (3*(3*L+1)+1)*3^a ≤ 3*(3*L+1)*2^t
  right : (3*L+1)*2^t ≤ (3*L+2)*3^a

/-- The frame of A5 for arbitrary words: g, t, a and b are fixed first.
**Every** word of length t and weight a accepted by the sieve conditions
gives a primitive high cycle through x = C/g. -/
theorem frame_gen (M L r : Nat) (pm : 0<M) (cr : r.Coprime M) :
    ∃ g, 0<g ∧ g.Coprime 6 ∧ ∀ N0, ∃ t a b : Nat, N0 ≤ t ∧ L<b ∧ b%M = r%M ∧
      b%2=1 ∧ b%3≠0 ∧ a < t ∧ t ≤ 2*a ∧ 4*a ≤ 3*t ∧ Scale L g t a b ∧ ∃ D : Nat,
        D < 2^t ∧ D.Coprime 6 ∧ g ∣ D ∧ D/g = b ∧
        ∀ v : List Bool, v.length = t → count v = a → g ∣ Family.correction v →
          (Family.correction v/g).Coprime (D/g) →
          (Family.correction v/g).Coprime b ∧
          trace b (Family.correction v/g) v (Family.correction v/g) ∧
          ∀ k, L*b < runB b (Family.correction v/g) k := by
  obtain ⟨k,g,P,G,k1,gpos,cg,pP,_,cong⟩ := setup M r pm cr
  refine ⟨g,gpos,cg,fun N0 => ?_⟩
  let c := 3*L+1
  let N := N0+8+3*c*g*(L+1)
  obtain ⟨I,J,lJ,w1,w2⟩ := window c k P N (by omega) k1 pP
  have eq := cong I J
  generalize ht : 2*k+P*I = t at w1 w2 eq
  generalize ha : k+P*J = a at w1 w2 eq
  have pa : 0<3^a := Nat.pow_pos (by decide)
  have aJ : J ≤ a := by rw [← ha]; have := Nat.le_mul_of_pos_left J pP; omega
  have lt : 3^a < 2^t := by
    have : 3*c*3^a < 3*c*2^t := by rw [Nat.add_mul] at w1; omega
    exact Nat.lt_of_mul_lt_mul_left this
  let D := 2^t-3^a
  have eD : 2^t = 3^a+D := by omega
  obtain ⟨gD,bM⟩ := eq D eD
  have a_t : a < t := by
    apply Nat.lt_of_not_ge; intro h
    have := Nat.pow_le_pow_right (show 0<2 by decide) h
    have := Nat.pow_le_pow_left (show 2≤3 by decide) a
    omega
  have a1 : 1 ≤ a := by omega
  have t2a : t ≤ 2*a := by
    apply Nat.le_of_not_gt; intro h
    have u : 2^(2*a+1) ≤ 2^t := Nat.pow_le_pow_right (by decide) h
    have v : 3^a < 4^a := Nat.pow_lt_pow_left (by decide) (by omega)
    have f : 2^(2*a+1) = 2*4^a := by rw [Nat.pow_succ,Nat.pow_mul,show (2:Nat)^2 = 4 from rfl]; omega
    have : c*2^t ≤ 2*c*3^a := by
      have := Nat.mul_le_mul_right (3^a) (show c+1 ≤ 2*c by omega); omega
    have := Nat.mul_le_mul_left c (show 2*4^a ≤ 2^t by omega)
    have := Nat.mul_lt_mul_of_pos_left v (show 0<2*c by omega)
    grind
  have a43 : 4*a ≤ 3*t := by
    apply Nat.le_of_not_gt; intro h
    have u : (3^a)^4 < (2^t)^4 := Nat.pow_lt_pow_left lt (by decide)
    have v : 3^(3*t+1) ≤ 3^(4*a) := Nat.pow_le_pow_right (by decide) h
    have w : 16^t ≤ 27^t := Nat.pow_le_pow_left (by decide) t
    have e1 : (3^a)^4 = 3^(4*a) := by rw [← Nat.pow_mul,Nat.mul_comm]
    have e2 : (2^t)^4 = 16^t := by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,show (2:Nat)^4 = 16 from rfl]
    have e3 : 3^(3*t+1) = 3*27^t := by rw [Nat.pow_succ,Nat.pow_mul,show (3:Nat)^3 = 27 from rfl]; omega
    have : 0 < 16^t := Nat.pow_pos (by decide)
    omega
  let n := t/8
  let b := D/g
  have eb : g*b = D := Nat.mul_div_cancel' gD
  have Dpos : D%2=1 := by
    have : 2^t%2=0 := Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 (show 1 ≤ t by omega))
    have := odd_pow a; omega
  have D3 : D%3≠0 := by
    have := pow_unit t
    have : 3^a%3=0 := Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 3 a1)
    omega
  have ob : b%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one b with e|e
    · have : D%2=0 := by rw [← eb,Nat.mul_mod,e]; simp
      omega
    · exact e
  have b3 : b%3≠0 := by
    intro e
    have : D%3=0 := by rw [← eb,Nat.mul_mod,e]; simp
    exact D3 this
  have lb : L<b := by
    have big : 3^a ≤ 3*c*D := by
      have h := w1
      rw [eD] at h
      have e1 : (3*c+1)*3^a = 3*c*3^a+3^a := by rw [Nat.add_mul,Nat.one_mul]
      have e2 : 3*c*(3^a+D) = 3*c*3^a+3*c*D := Nat.mul_add ..
      omega
    have : 3*c*g*(L+1) ≤ 3^a :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1<3)))
    have : 3*c*(g*(L+1)) ≤ 3*c*(g*b) := by rw [eb]; grind
    have := Nat.le_of_mul_le_mul_left this (show 0<3*c by omega)
    have := Nat.le_of_mul_le_mul_left this gpos
    omega
  refine ⟨t,a,b,by omega,lb,bM,ob,b3,a_t,t2a,a43,
    ⟨t2a,a43,by rw [eb,eD],w1,w2⟩,D,by omega,coprime6 Dpos D3,gD,rfl,
    fun v vl vc gC cop => ?_⟩
  let C := Family.correction v
  let x := C/g
  have ex : g*x = C := Nat.mul_div_cancel' gC
  have tr : trace b x v x := by
    apply realize ob
    rw [vl,vc,eD,Nat.add_mul,← eb,show Family.correction v = g*x from ex.symm]; grind
  have high := high_cycle ob (by omega) _ (by omega) tr
    (by rw [vl,vc]; change c*2^t ≤ (c+1)*3^a; exact w2)
  exact ⟨cop,tr,high⟩

/-- The frame of A5: g, t and b are fixed before the prefix. For every
prefix of length t/8 there is a split o, z such that **every** pair choice
w accepted by the sieve conditions gives a primitive high cycle through
x = C/g. `T` is the sieve threshold as a function of g. -/
theorem frame (M L r : Nat) (pm : 0<M) (cr : r.Coprime M) (T : Nat → Nat) :
    ∃ g, 0<g ∧ g.Coprime 6 ∧ ∀ N0, ∃ t b : Nat, T g ≤ t ∧ N0 ≤ t ∧ L<b ∧ b%M = r%M ∧ b%2=1 ∧ b%3≠0 ∧
      ∀ p : List Bool, p.length = t/8 → ∃ o z D : Nat,
        p.length+2*(t/8)+o+z = t ∧ D < 2^t ∧ D.Coprime 6 ∧ g ∣ D ∧ D/g = b ∧
        ∀ w : List Bool, w.length = t/8 → g ∣ Family.correction (word p w o z) →
          (Family.correction (word p w o z)/g).Coprime (D/g) →
          (Family.correction (word p w o z)/g).Coprime b ∧
          trace b (Family.correction (word p w o z)/g) (word p w o z)
            (Family.correction (word p w o z)/g) ∧
          (word p w o z).length = t ∧
          ∀ k, L*b < runB b (Family.correction (word p w o z)/g) k := by
  obtain ⟨g,gpos,cg,fr⟩ := frame_gen M L r pm cr
  refine ⟨g,gpos,cg,fun N0 => ?_⟩
  obtain ⟨t,a,b,h1,lb,bM,ob,b3,a_t,t2a,a43,_,D,hD,cD,gD,eDb,all⟩ := fr (T g+N0)
  refine ⟨t,b,by omega,by omega,lb,bM,ob,b3,fun p pl => ?_⟩
  have cp := count_le p
  let n := t/8
  let o := a-count p-n
  let z := t-3*n-o
  have split : p.length+2*(t/8)+o+z = t := by
    change p.length+2*n+o+z = t; unfold z o; omega
  refine ⟨o,z,D,split,hD,cD,gD,eDb,fun w wl gC cop => ?_⟩
  have len : (word p w o z).length = t := by rw [word_length,wl,pl]; omega
  have cnt : count (word p w o z) = a := by rw [word_count,wl]; unfold o; omega
  obtain ⟨c1,c2,c3⟩ := all _ len cnt gC cop
  exact ⟨c1,c2,len,c3⟩

/-- **A5, uniform in the prefix.** For arbitrarily long t one translation b
serves every prefix of length t/8: each one begins the parity word of a
primitive T_b cycle of length t whose values all exceed L·b. -/
theorem uniform (M L r : Nat) (pm : 0<M) (cr : r.Coprime M) (N0 : Nat)
    (sieve : ∀ g, 0<g → g.Coprime 6 → Sieve g) :
    ∃ t b : Nat, N0 ≤ t ∧ L<b ∧ b%M = r%M ∧ b%2=1 ∧ b%3≠0 ∧
      ∀ p : List Bool, p.length = t/8 → ∃ x : Nat, ∃ tail : List Bool, x.Coprime b ∧
        trace b x (p++tail) x ∧ (p++tail).length = t ∧ ∀ k, L*b < runB b x k := by
  have pick (g : Nat) : ∃ T, 0<g → g.Coprime 6 → ∀ t D (p : List Bool) (o z : Nat),
      T ≤ t → p.length = t/8 → p.length+2*(t/8)+o+z = t → D < 2^t → D.Coprime 6 → g ∣ D →
      ∃ w : List Bool, w.length = t/8 ∧ g ∣ Family.correction (word p w o z) ∧
        (Family.correction (word p w o z)/g).Coprime (D/g) := by
    by_cases h : 0<g ∧ g.Coprime 6
    · obtain ⟨T,hT⟩ := sieve g h.1 h.2
      exact ⟨T,fun _ _ => hT⟩
    · exact ⟨0,fun a b => absurd ⟨a,b⟩ h⟩
  obtain ⟨g,gpos,cg,fr⟩ := frame M L r pm cr (fun g => Classical.choose (pick g))
  obtain ⟨t,b,Tt,lt,lb,bM,ob,b3,all⟩ := fr N0
  refine ⟨t,b,lt,lb,bM,ob,b3,fun p pl => ?_⟩
  obtain ⟨o,z,D,split,hD,cD,gD,_,each⟩ := all p pl
  obtain ⟨w,wl,gC,cop⟩ := Classical.choose_spec (pick g) gpos cg t D p o z Tt pl split hD cD gD
  obtain ⟨cx,tr,len,high⟩ := each w wl gC cop
  have e : p ++ (pairs w ++ List.replicate o true ++ List.replicate z false) = word p w o z := by
    simp [word]
  exact ⟨_,pairs w ++ List.replicate o true ++ List.replicate z false,cx,e ▸ tr,e ▸ len,high⟩

/-- **A5, conditional on `Sieve`.** For every modulus M, residue r prime to
M, cutoff L and prescribed parity word q there is a translation b ≡ r mod M,
coprime to 6, with a primitive cycle of T_b whose parity word begins with q
and whose every value exceeds L·b. -/
theorem combined (M L r : Nat) (pm : 0<M) (cr : r.Coprime M) (q : List Bool)
    (sieve : ∀ g, 0<g → g.Coprime 6 → Sieve g) :
    ∃ b x : Nat, ∃ tail : List Bool, L<b ∧ b%M = r%M ∧ b%2=1 ∧ b%3≠0 ∧ x.Coprime b ∧
      trace b x (q++tail) x ∧ ∀ k, L*b < runB b x k := by
  obtain ⟨t,b,lt,lb,bM,ob,b3,all⟩ := uniform M L r pm cr (8*q.length+8) sieve
  obtain ⟨x,tail,cop,tr,_,high⟩ := all (q ++ List.replicate (t/8-q.length) false) (by simp; omega)
  exact ⟨b,x,List.replicate (t/8-q.length) false ++ tail,lb,bM,ob,b3,cop,
    by simpa using tr,high⟩

end Collatz.Combined
