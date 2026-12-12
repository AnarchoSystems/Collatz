import obstructions.sign.Reflection
import obstructions.least.Exit
import Collatz.Mirror

/-!
A conditional application of abc to repeated expanding blocks after a rise.
The prime support test a*b*(a+b) ∣ R^k permits any multiple R of the
radical. The hypothesis is an argument to the theorems below.
-/
namespace Collatz.Diophantine

def ABC (q B : Nat) : Prop :=
  ∀ a b R k : Nat, 0<a → 0<b → a.Coprime b → a*b*(a+b) ∣ R^k →
    (a+b)^q ≤ B*R^(q+1)

private theorem support (x n k : Nat) (l : 1 ≤ k) (t : n ≤ k) (v : Nat) :
    x^n*v ∣ (x*v)^k := by
  rw [Nat.mul_pow]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ t) (by simpa using Nat.pow_dvd_pow v l)

/-- Cancel the gcd while retaining the saving from both prime powers. -/
theorem powers {q B a t M K U : Nat} (abc : ABC q B)
    (pm : 0<M) (pk : 0<K) (h : 3^a*M + K = 2^t*U) :
    (2^t*U)^q ≤ B*(6*M*K*U)^(q+1) := by
  let X := 3^a*M
  let g := X.gcd K
  let x := X/g
  let y := K/g
  have px : 0<X := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  have pg : 0<g := Nat.gcd_pos_of_pos_left K px
  have dx : g ∣ X := Nat.gcd_dvd_left ..
  have dy : g ∣ K := Nat.gcd_dvd_right ..
  have ex : g*x=X := Nat.mul_div_cancel' dx
  have ey : g*y=K := Nat.mul_div_cancel' dy
  have eq : g*(x+y)=2^t*U := by rw [Nat.mul_add,ex,ey]; exact h
  have l : 0<x := Nat.pos_of_mul_pos_left (show 0<g*x by rwa [ex])
  have r : 0<y := Nat.pos_of_mul_pos_left (show 0<g*y by rwa [ey])
  let k := a+t+1
  have u : x ∣ (3*M)^k := Nat.dvd_trans (Nat.div_dvd_of_dvd dx)
    (support 3 a k (by unfold k; omega) (by unfold k; omega) _)
  have v : y ∣ y^k := by simpa using Nat.pow_dvd_pow y (show 1≤k by unfold k; omega)
  have w : x+y ∣ (2*U)^k := Nat.dvd_trans (show x+y ∣ 2^t*U by
    rw [← eq]; exact Nat.dvd_mul_left ..) (support 2 t k (by unfold k; omega) (by unfold k; omega) _)
  have s := Nat.mul_dvd_mul (Nat.mul_dvd_mul u v) w
  rw [← Nat.mul_pow,← Nat.mul_pow] at s
  have bound := abc x y _ k l r (Nat.coprime_div_gcd_div_gcd pg) s
  rw [← eq,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right pg (by omega : q ≤ q+1)) bound)
  rw [Nat.mul_left_comm _ B,← Nat.mul_pow,show g*(3*M*y*(2*U))=6*M*K*U by
    rw [← ey]; rw [show (6:Nat)=3*2 by decide]; ac_rfl]
  exact Nat.le_refl _

theorem compression {q B a t M K : Nat} (abc : ABC q B)
    (pm : 0<M) (pk : 0<K) (h : 2^t ∣ 3^a*M+K) :
    (2^t)^(q+1) ≤ B*(6*M*K)^(q+1)*(3^a*M+K) := by
  obtain ⟨U,e⟩ := h
  have pos : 0<U := Nat.pos_of_mul_pos_left (show 0<2^t*U by rw [←e]; omega)
  have f := Nat.mul_le_mul_right (2^t*U) (powers abc pm pk e)
  rw [← Nat.pow_succ,Nat.mul_pow,Nat.mul_pow (6*M*K),← Nat.mul_assoc B,
    Nat.mul_right_comm _ (U^(q+1))] at f
  rw [e]
  exact Nat.le_of_mul_le_mul_right f (Nat.pow_pos pos)

/-- The same affine block at every one of r consecutive positions spaced
p steps apart. Its expanding slope is A/D with A = D+L and L positive. -/
def Repeats (T : Nat → Nat) (D L C : Nat) (plus : Bool) : Nat → Nat → Prop
  | _, 0 => True
  | x, r+1 =>
    (if plus then D*T x = (D+L)*x+C else D*T x+C = (D+L)*x) ∧
    Repeats T D L C plus (T x) r

theorem divisor {D L C x r : Nat} {T : Nat → Nat} (cop : D.Coprime (D+L))
    (h : Repeats T D L C true x r) : D^r ∣ L*x+C := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    obtain ⟨e,b⟩ := h
    change D*T x = (D+L)*x+C at e
    have d := Nat.mul_dvd_mul (Nat.dvd_refl D) (ih b)
    have v : D*(L*T x+C)=(D+L)*(L*x+C) := by
      rw [Nat.mul_add,Nat.mul_left_comm,e,Nat.mul_add L,Nat.mul_left_comm L (D+L),
        Nat.mul_add (D+L),Nat.add_mul D L C]
      omega
    rw [v,← Nat.pow_succ'] at d
    exact (cop.pow_left _).dvd_of_dvd_mul_left d

/-- Each shortcut satisfies 2(Tx+1) ≥ 3^(x mod 2)(x+1). -/
theorem floor (z p : Nat) :
    3^odds z p*(z+1) ≤ 2^p*(run z p+1) := by
  induction p generalizing z with
  | zero => simp [run,odds]
  | succ p ih =>
    have stepBound : 3^(z%2)*(z+1) ≤ 2*(step z+1) := by
      unfold step
      split
      · rename_i h; rw [h]; omega
      rw [show z%2=1 by omega]; omega
    rw [run,odds,Nat.pow_add,Nat.mul_comm (3^(z%2)),Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ stepBound)
    rw [Nat.mul_left_comm,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih _)

/-- The powers of two forced by the repetitions multiply the factor
from the halving. The remaining summand is positive for the plus sign. -/
theorem junction {z a m p r L C : Nat} (rise : 2*z+1=3^a*m)
    (slope : 2^p+L=3^odds z p) (_pos : 0<L) (len : 0<r)
    (rep : Repeats (fun x => run x p) (2^p) L C true z r) :
    L ≤ C ∧ 2^(p*r+1) ∣ 3^a*(m*L)+(2*C-L) := by
  have cop : (2^p).Coprime (2^p+L) := by
    rw [slope]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have f := divisor cop rep
  have e : 2^p*run z p=(2^p+L)*z+C := by
    cases r with
    | zero => omega
    | succ r => exact rep.1
  have v := floor z p
  rw [← slope,Nat.mul_add,Nat.mul_one,Nat.mul_add (2^p) (run z p),Nat.mul_one,e] at v
  refine ⟨by omega,?_⟩
  rw [Nat.pow_succ,Nat.pow_mul,← Nat.mul_assoc (3^a),← rise,Nat.add_mul,Nat.one_mul,
    Nat.mul_assoc 2,Nat.mul_comm z L,show 2*(L*z)+L+(2*C-L)=(L*z+C)*2 by omega]
  exact Nat.mul_dvd_mul f (Nat.dvd_refl 2)

theorem limit {q B z a m p r L C : Nat} (abc : ABC q B) (pm : 0<m)
    (rise : 2*z+1=3^a*m) (slope : 2^p+L=3^odds z p) (pos : 0<L) (len : 0<r)
    (rep : Repeats (fun x => run x p) (2^p) L C true z r) :
    (2^(p*r+1))^(q+1) ≤
      B*(6*(m*L)*(2*C-L))^(q+1)*(3^a*(m*L)+(2*C-L)) := by
  obtain ⟨v,d⟩ := junction rise slope pos len rep
  exact compression abc (Nat.mul_pos pm pos) (by omega) d

/-- The arithmetic hypothesis really occurs at the first two rises of
a least positive counterexample, independently of its eventual behaviour. -/
theorem first_two {n : Nat} (least : Exit.Least n) :
    ∃ a m b u z, 0<a ∧ m%2=1 ∧ 0<b ∧ u%2=1 ∧ n+1=2^a*m ∧
      run n (a+1)=z ∧ 2*z+1=3^a*m ∧ z+1=2^b*u ∧
      run z b=3^b*u-1 ∧ 3^a*m+1=2^(b+1)*u := by
  obtain ⟨a,m,odd,e⟩ := strip (n+1) (by omega)
  have no := least.odd
  have pm : 0<m := by omega
  cases a with
  | zero => simp at e; omega
  | succ a =>
    have g := (least.exit pm odd e).1
    have d : 3^(a+1)*m = 3*(3^a*m) := by rw [Nat.pow_succ',Nat.mul_assoc]
    let z := (3^(a+1)*m-1)/2
    have w : 2*z+1 = 3^(a+1)*m := by unfold z; omega
    obtain ⟨b,u,ou,h⟩ := strip (z+1) (by omega)
    have pb : 0<b := by cases b with
      | zero => simp at h; omega
      | succ => omega
    refine ⟨a+1,m,b,u,z,by omega,odd,pb,ou,e,?_,w,h,?_,?_⟩
    · have r := (block (a+1) 1 m z pm (by omega)).1
      rwa [← e,Nat.add_sub_cancel] at r
    · have r := (climb b u (by omega)).1
      rwa [← h,Nat.add_sub_cancel] at r
    · rw [Nat.pow_succ' (m:=2),Nat.mul_assoc,← h]; omega

theorem second_rise {q B n : Nat} (abc : ABC q B) (least : Exit.Least n) :
    ∃ a m b u, 0<a ∧ m%2=1 ∧ 0<b ∧ u%2=1 ∧ n+1=2^a*m ∧
      3^a*m+1=2^(b+1)*u ∧ (2^(b+1))^(q+1) ≤ B*(6*m)^(q+1)*(3^a*m+1) := by
  obtain ⟨a,m,b,u,z,pa,pm,pb,pu,e,_,_,_,_,f⟩ := first_two least
  refine ⟨a,m,b,u,pa,pm,pb,pu,e,f,?_⟩
  simpa only [Nat.mul_one] using compression abc (by omega : 0<m) (by decide : 0<1)
    (show 2^(b+1) ∣ 3^a*m+1 from ⟨u,f⟩)

/-- On the minus side the expanding block can be an exact fixed point.
Here 2z−1=9, C=5, L=1 and 3^a m L − (2C−L) vanishes. -/
theorem mirror_repeat (r : Nat) :
    Repeats (fun x => Mirror.run x 3) (2^3) 1 5 false 5 r := by
  induction r with
  | zero => trivial
  | succ r ih => exact ⟨by decide,ih⟩

theorem mirror_breaks (B q : Nat) :
    ∃ r : Nat, 0<r ∧ Repeats (fun x => Mirror.run x 3) (2^3) 1 5 false 5 r ∧
      B*(6*(1*1)*(2*5-1))^(q+1)*(3^2*(1*1)+(2*5-1)) < (2^(3*r+1))^(q+1) := by
  let M := B*(6*(1*1)*(2*5-1))^(q+1)*(3^2*(1*1)+(2*5-1))
  refine ⟨M+1,by omega,mirror_repeat _,?_⟩
  apply Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=M))
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (by omega : M≤3*(M+1)+1)
    (Nat.le_mul_of_pos_right _ (by omega)))

/-- The reflected 5 pattern on ordinary positive inputs. -/
theorem shadow {z r : Nat} (h : 2^(3*r) ∣ z+5) :
    Repeats (fun x => run x 3) (2^3) 1 5 true z r := by
  induction r generalizing z with
  | zero => trivial
  | succ r ih =>
    rw [Nat.mul_succ,Nat.pow_add] at h
    obtain ⟨v,e⟩ := h
    rw [Nat.mul_right_comm] at e
    let j := 2^(3*r)*v
    change z+5=j*8 at e
    have eq : 8*run z 3 = 9*z+5 := by
      rw [show z=3+2^3*(j-1) by omega,affine]
      change 8*(4+3^2*(j-1))=9*(3+2^3*(j-1))+5
      omega
    refine ⟨eq,ih ?_⟩
    refine ⟨v*9,?_⟩
    rw [← Nat.mul_assoc]
    change run z 3+5=j*9
    omega

/-- Solve 3^a*m = −1 modulo 2^k with the least positive representative. -/
theorem inverse (a k : Nat) (p : 0<k) :
    ∃ m, m%2=1 ∧ m<2^k ∧ 2^k ∣ 3^a*m+1 := by
  let A := 3^a
  let D := 2^k
  obtain ⟨j,l,e⟩ := Progressions.period D A (Nat.pow_pos (by decide))
    (((by decide : Nat.Coprime 2 3).pow_right a).pow_left k)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤j from l)
  have pd : 0<D := Nat.pow_pos (by decide)
  let m := (A^i*(D-1))%D
  have v : D ∣ A*m+1 := by
    unfold Progressions.EqMod at e
    rw [Nat.add_comm 1,Nat.pow_succ'] at e
    apply Nat.dvd_of_mod_eq_zero
    unfold m
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod,← Nat.mul_assoc,
      Nat.mul_mod,e,← Nat.mul_mod,Nat.one_mul,← Nat.add_mod,
      Nat.sub_add_cancel pd,Nat.mod_self]
  have even := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1≤k from p)) v
  change 2 ∣ A*m+1 at even
  have odd := Nat.mod_eq_zero_of_dvd even
  rw [Nat.add_mod,Nat.mul_mod] at odd
  have : A%2=1 := odd_pow _
  rw [this] at odd
  exact ⟨m,by omega,Nat.mod_lt _ pd,v⟩

/-- For *every* first rise of length a+2 and desired number r of copies,
some odd cofactor below 2^(3r+1) suffices. -/
theorem sharp (a r : Nat) :
    ∃ m z, m%2=1 ∧ m<2^(3*r+1) ∧ 2*z+1=3^(a+2)*m ∧
      run (2^(a+2)*m-1) (a+2+1)=z ∧
      Repeats (fun x => run x 3) (2^3) 1 5 true z r := by
  obtain ⟨m,odd,small,v,f⟩ := inverse a (3*r+1) (by omega)
  rw [Nat.pow_succ',Nat.mul_assoc] at f
  let z := (3^(a+2)*m-1)/2
  have e : 3^(a+2)*m=3^a*m*9 := by rw [Nat.pow_add,Nat.mul_right_comm]
  have u : 2*z+1=3^(a+2)*m := by unfold z; omega
  refine ⟨m,z,odd,small,u,(block _ 1 m z (by omega) (by omega)).1,shadow ?_⟩
  refine ⟨v*9,?_⟩
  rw [← Nat.mul_assoc]
  omega

/-- Cancel the common factor 9 in the reflected-5 test. -/
theorem five_limit {q B a m z r : Nat} (abc : ABC q B) (pm : 0<m)
    (rise : 2*z+1=3^(a+2)*m)
    (rep : Repeats (fun x => run x 3) (2^3) 1 5 true z r) :
    (2^(3*r+1))^(q+1) ≤ B*(6*m)^(q+1)*(3^a*m+1) := by
  have v := divisor (by decide : (2^3).Coprime (2^3+1)) rep
  rw [Nat.one_mul,← Nat.pow_mul] at v
  obtain ⟨j,g⟩ := v
  rw [Nat.pow_add,Nat.mul_right_comm] at rise
  have d : 2^(3*r+1) ∣ 9*(3^a*m+1) := by
    refine ⟨j,?_⟩
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega
  have h := ((by decide : Nat.Coprime 2 9).pow_left _).dvd_of_dvd_mul_left d
  simpa only [Nat.mul_one] using compression abc pm (by decide : 0<1) h

/-- Exact parity agreement between a positive and a reflected orbit. -/
def Match (x y t : Nat) :=
  ∀ i, i<t → run x i % 2 = Mirror.run y i % 2

theorem match_iff (x y t : Nat) : Match x y t ↔ 2^t ∣ x+y := by
  induction t generalizing x y with
  | zero => simp [Match]
  | succ t ih =>
    have peel : Match x y (t+1) ↔ x%2=y%2 ∧ Match (step x) (Mirror.step y) t := by
      refine ⟨fun f => ⟨f 0 (by omega),fun i l => f (i+1) (by omega)⟩,?_⟩
      rintro ⟨p,h⟩ (_|i) l
      · exact p
      exact h i (by omega)
    rw [peel,ih,Nat.pow_succ']
    by_cases q : x%2=y%2
    · rw [and_iff_right q]
      have e : 2 ∣ x+y := by omega
      have m (A : Nat) (u : Nat.Coprime 2 A)
          (v : 2*(step x + Mirror.step y) = A*(x+y)) :
          2^t ∣ step x + Mirror.step y ↔ 2*2^t ∣ x+y := by
        constructor
        · intro d
          have b := Nat.mul_dvd_mul (Nat.dvd_refl 2) d
          rw [v,← Nat.pow_succ'] at b
          rw [← Nat.pow_succ']
          exact (u.pow_left _).dvd_of_dvd_mul_left b
        intro d
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
        rw [v]
        exact Nat.dvd_trans d (Nat.dvd_mul_left ..)
      rcases Reflection.pair e with h|h
      · apply m 1 (by decide); simpa using h.1
      exact m 3 (by decide) h.1
    have no : ¬2*2^t ∣ x+y := fun d => by
      have := Nat.dvd_trans (Nat.dvd_mul_right 2 (2^t)) d
      omega
    simp [q,no]

/-- The rise length d of a mirror start and the corresponding extra d
plus steps cancel. Only the two odd cofactors and the excess a remain. -/
theorem transfer {a d m v z s : Nat} (t : Nat)
    (pos : 2*z+1=3^(a+d)*m) (neg : 2*s=3^d*v+1) :
    Match z s t ↔ 2^(t+1) ∣ 3^a*m+v := by
  rw [match_iff]
  have e : 2*(z+s)=3^d*(3^a*m+v) := by
    rw [Nat.pow_add,Nat.mul_comm (3^a),Nat.mul_assoc] at pos
    rw [Nat.mul_add (3^d)]
    omega
  constructor
  · intro q
    have f := Nat.mul_dvd_mul (Nat.dvd_refl 2) q
    rw [e,← Nat.pow_succ'] at f
    exact (((by decide : Nat.Coprime 2 3).pow_right d).pow_left _).dvd_of_dvd_mul_left f
  intro q
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
  rw [e,← Nat.pow_succ']
  exact Nat.dvd_trans q (Nat.dvd_mul_left ..)

def after (a m : Nat) := (3^a*m-1)/2

theorem after_eq {m : Nat} (a : Nat) (odd : m%2=1) :
    2*after a m+1=3^a*m := by
  have h : 3^a*m%2=1 := by rw [Nat.mul_mod,odd_pow,odd]
  unfold after; omega

theorem after_run {m : Nat} (a : Nat) (odd : m%2=1) :
    run (2^a*m-1) (a+1) = after a m :=
  (block a 1 m _ (by omega) (by have := after_eq a odd; omega)).1

theorem two_cycles :
    Mirror.run 5 2=10 ∧ Mirror.run 5 3=5 ∧
    Mirror.run 17 5=41 ∧ Mirror.run 41 11=41 := by decide

theorem same_length {m : Nat} (odd : m%2=1) (a t : Nat) :
    Match (after (a+2) m) 5 t ↔ Match (after (a+4) m) 41 t := by
  rw [transfer (a:=a) (d:=2) (v:=1) t (after_eq _ odd) (by decide),
      transfer (a:=a) (d:=4) (v:=1) t (after_eq _ odd) (by decide)]

theorem shadow_bound {q B a d m v s t : Nat} (abc : ABC q B)
    (odd : m%2=1) (pv : 0<v) (neg : 2*s=3^d*v+1)
    (h : Match (after (a+d) m) s t) :
    (2^(t+1))^(q+1) ≤ B*(6*m*v)^(q+1)*(3^a*m+v) :=
  compression abc (by omega) pv ((transfer t (after_eq _ odd) neg).mp h)

/-- The sign rules out even two matched steps for a pure power-of-three
cofactor, without abc. This includes m=1. -/
theorem short {d s : Nat} (neg : 2*s=3^d*1+1) (a j : Nat) :
    ¬ Match (after (a+d) (3^j)) s 2 := by
  intro h
  have v := (transfer 2 (after_eq _ (odd_pow j)) neg).mp h
  rw [← Nat.pow_add] at v
  have r (k : Nat) : 3^k%8=1 ∨ 3^k%8=3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_mod]
      rcases ih with g|g <;> rw [g] <;> decide
  have := r (a+j)
  omega

open Progressions

theorem mod16 (d : Nat) :
    3^d%16 = (if d%4=0 then 1 else if d%4=1 then 3 else if d%4=2 then 9 else 11) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    repeat' first | omega | split

theorem spacing (k d : Nat) (e : EqMod (2^(k+2)) (3^d) 1) : 2^k ∣ d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      have := mod16 d
      unfold EqMod at e
      split at this <;> try omega
      all_goals split at this <;> try omega
      all_goals split at this <;> omega
    | succ k =>
      have s := e.weaken (Nat.pow_dvd_pow 2 (show 4 ≤ k+1+1+2 by omega))
      unfold EqMod at s
      change 3^d%16=1 at s
      rw [mod16] at s
      have m : d%4=0 := by repeat' first | omega | split at s
      let j := d/2
      have even : j%2=0 := by unfold j; omega
      have repr : d=j+j := by unfold j; omega
      have a : 3^j%4=1 := by
        have := mod16 j
        split at this <;> try omega
        all_goals split at this <;> try omega
        all_goals split at this <;> omega
      let v := (3^j+1)/2
      have odd : v%2=1 := by unfold v; omega
      have g : EqMod (2^(k+1+2)) (3^j) 1 := by
        have pos : 0<3^j := Nat.pow_pos (by decide)
        apply (EqMod.diff pos).mpr
        apply ((unit2 odd).symm.pow_left _).dvd_of_dvd_mul_right
        apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0<2)
        rw [Nat.mul_assoc,show v*2=3^j+1 by unfold v; omega,
          Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,
          show 3^j*3^j+3^j-(3^j+1)=3^j*3^j-1 by omega,← Nat.pow_add,← repr,
          ← Nat.pow_succ]
        exact (EqMod.diff (Nat.pow_pos (by decide))).mp e
      rw [repr,← Nat.mul_two,Nat.pow_succ]
      exact Nat.mul_dvd_mul (ih j g) (Nat.dvd_refl 2)

/-- With the two cofactors fixed, t+1 matched steps restrict the excess
rise length to a single residue class modulo 2^t, unconditionally. -/
theorem rare {d s m v t a b : Nat} (odd : m%2=1) (neg : 2*s=3^d*v+1)
    (l : a≤b) (h : Match (after (a+d) m) s (t+1))
    (g : Match (after (b+d) m) s (t+1)) :
    2^t ∣ b-a := by
  have x := (transfer (t+1) (after_eq _ odd) neg).mp h
  have y := (transfer (t+1) (after_eq _ odd) neg).mp g
  have eq : EqMod (2^(t+2)) (3^b*m+v) (3^a*m+v) :=
    Eq.trans (Nat.mod_eq_zero_of_dvd y) (Nat.mod_eq_zero_of_dvd x).symm
  have p := eq.cancelAdd
  have f : EqMod (2^(t+2)) ((3^a*m)*3^(b-a)) ((3^a*m)*1) := by
    rw [Nat.mul_one,Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_of_le l]
    exact p
  have c : Nat.Coprime 2 (3^a*m) := (unit2 (by rw [Nat.mul_mod,odd_pow,odd])).symm
  exact spacing t _ (f.cancelMul (c.pow_left _))

theorem both (a t : Nat) :
    ∃ m, m%2=1 ∧ m<2^(t+1) ∧ Match (after (a+2) m) 5 t ∧
      Match (after (a+4) m) 41 t := by
  obtain ⟨m,odd,small,e⟩ := inverse a (t+1) (by omega)
  have f : Match (after (a+2) m) 5 t :=
    (transfer t (after_eq _ odd) (by decide : 2*5=3^2*1+1)).mpr e
  exact ⟨m,odd,small,f,(same_length odd a t).mp f⟩

end Collatz.Diophantine
