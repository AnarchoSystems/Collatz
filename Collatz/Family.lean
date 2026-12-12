import Collatz.Progressions

/-! Positive odd translations of the shortcut map. -/
namespace Collatz.Family
open Progressions

def stepB (b x : Nat) := if x%2=0 then x/2 else (3*x+b)/2

theorem at_one (x : Nat) : stepB 1 x = step x := rfl

def trace (b x : Nat) : List Bool → Nat → Prop
  | [], y => x=y
  | h::w, y => x%2=h.toNat ∧ trace b (stepB b x) w y

def count : List Bool → Nat
  | [] => 0
  | h::w => h.toNat + count w

def correction : List Bool → Nat
  | [] => 0
  | h::w => 2*correction w + h.toNat * 3^count w

/-- An integral endpoint forces every intermediate parity. -/
theorem realize {b : Nat} (o : b%2=1) (w : List Bool) (x y : Nat)
    (e : 2^w.length*y = 3^count w*x + b*correction w) :
    trace b x w y := by
  induction w generalizing x with
  | nil => simpa [count,correction,trace] using e.symm
  | cons h w ih =>
    rw [List.length_cons,Nat.pow_succ',count,correction,Nat.pow_add] at e
    have a : 2*(2^w.length*y)=3^count w*(3^h.toNat*x+b*h.toNat)+2*(b*correction w) := by
      rw [← Nat.mul_assoc,e,Nat.mul_add b,Nat.mul_add (3^count w)]
      ac_rfl
    have m := congrArg (·%2) a
    rw [Nat.add_mod (3^_ * _) _,Nat.mul_mod (3^count w),odd_pow] at m
    have p : x%2=h.toNat := by
      cases h <;> simp at m ⊢ <;> omega
    refine ⟨p,ih _ ?_⟩
    have l : 3^h.toNat*x+b*h.toNat=2*stepB b x := by
      unfold stepB
      cases h <;> simp at p ⊢ <;> split <;> omega
    rw [l,Nat.mul_left_comm (3^count w),← Nat.mul_add] at a
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) a

theorem zeros (n : Nat) (w : List Bool) :
    count (w ++ List.replicate n false) = count w ∧
    correction (w ++ List.replicate n false) = correction w := by
  induction w with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => simp [List.replicate_succ,count,correction,ih]
  | cons h w ih => simp [count,correction,ih]

private theorem pad (w : List Bool) (n : Nat) :
    count (w ++ List.replicate n true) = count w+n := by
  induction w with
  | nil =>
    simp only [List.nil_append,count,Nat.zero_add]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,count,ih,Nat.add_comm]
  | cons h w ih => simp [count,ih,Nat.add_assoc]

private theorem positive (w : List Bool) (h : 0<count w) : 0<correction w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    cases a with
    | false => simp [count] at h; simp [correction,ih h]
    | true => simp [correction]; have : 0<3^count w := Nat.pow_pos (by decide); omega

private theorem multiple {q u : Nat} (h : EqMod q u 1) (k : Nat) :
    EqMod q (u^k) 1 := by
  induction k with
  | zero => exact EqMod.refl _
  | succ k ih => rw [Nat.pow_succ]; simpa using ih.mul h

private theorem normalize {C D : Nat} (p : 0<C) (o : D%2=1)
    (L : Nat) (big : L*C<D) :
    ∃ b x, L<b ∧ b%2=1 ∧ b ∣ D ∧ 0<x ∧ x.Coprime b ∧ D*x=b*C := by
  let g := C.gcd D
  have pg : 0<g := Nat.gcd_pos_of_pos_left _ p
  let b := D/g
  let x := C/g
  have eb : g*b=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have ex : g*x=C := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have lb : L<b := by
    have := Nat.le_of_dvd p (show g∣C from Nat.gcd_dvd_left ..)
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    rw [eb,Nat.mul_comm g L]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left L this) big
  have odd : b%2=1 := by
    rw [← eb,Nat.mul_mod] at o
    by_cases h : b%2=0
    · rw [h] at o; contradiction
    omega
  refine ⟨b,x,lb,odd,⟨g,by rw [Nat.mul_comm,eb]⟩,
    Nat.pos_of_mul_pos_left (show 0<g*x by rwa [ex]),Nat.coprime_div_gcd_div_gcd pg,?_⟩
  rw [← eb,← ex]; ac_rfl

private theorem large_end (u v : List Bool) (p : 0<correction v) :
    2^u.length ≤ correction (u++v) := by
  induction u with
  | nil => simp; exact p
  | cons h u ih =>
    rw [List.length_cons,Nat.pow_succ',List.cons_append,correction]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Nat.le_add_right ..)

private theorem construct (w : List Bool) (q L : Nat) (pq : 0<q) (cq : q.Coprime 6) :
    ∃ b x : Nat, ∃ tail : List Bool, ∃ n : Nat, L<b ∧ b%2=1 ∧ b%3≠0 ∧ q.Coprime b ∧
      L<x ∧ x.Coprime b ∧ 2^(w++tail).length*(L+1) ≤ b/2 ∧
      trace b x (true :: ((w++tail) ++ List.replicate n false)) x := by
  have two := Nat.Coprime.coprime_dvd_right (by decide : 2∣6) cq
  have three := Nat.Coprime.coprime_dvd_right (by decide : 3∣6) cq
  obtain ⟨i,pi,hi⟩ := period q 3 pq three
  let a := i*count (true::w)+1
  let gap := L*3^a
  let u := (true::w) ++ List.replicate gap false
  have au : count u < a := by
    rw [show count u=count (true::w) from (zeros gap _).1]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ pi)
  let padword := List.replicate (a-count u) true
  let v := u ++ padword
  have ca : count v=a := by
    unfold v padword
    rw [pad]; omega
  let C := correction v
  have bigC : L*3^a < C := by
    have e : 0<count padword := by
      have := pad [] (a-count u)
      simp only [List.nil_append,count,Nat.zero_add] at this
      unfold padword; omega
    have h : gap ≤ u.length := by simp [u]; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)
      (large_end u padword (positive _ e))
  have pc : 0<C := Nat.lt_of_le_of_lt (Nat.zero_le _) bigC
  have oc : C%2=1 := by
    change correction (true :: ((w ++ List.replicate gap false) ++ padword))%2=1
    rw [correction,Bool.toNat_true,Nat.one_mul]
    have := odd_pow (count ((w ++ List.replicate gap false) ++ padword))
    omega
  obtain ⟨j,pj,hj⟩ := period (q*C) 2 (Nat.mul_pos pq pc) (two.mul_left (unit2 oc))
  let B := 2^v.length*(L+1)+L
  let m := B*C+3^a+v.length+1
  let t := j*m
  have mt : m≤t := Nat.le_mul_of_pos_left _ pj
  have h : B*C+3^a < 2^t := Nat.lt_of_le_of_lt (by unfold m at mt; omega) Nat.lt_two_pow_self
  let D := 2^t-3^a
  have eq : D+3^a=2^t := by unfold D; omega
  have ot : 2^t%2=0 := by
    have pt : 0<t := Nat.lt_of_lt_of_le (Nat.succ_pos _) mt
    exact Nat.mod_eq_zero_of_dvd (by simpa using Nat.pow_dvd_pow 2 pt)
  have od : D%2=1 := by have := odd_pow a; omega
  have md : D%3≠0 := by
    have := pow_unit t
    have z : 3^a%3=0 := Nat.mod_eq_zero_of_dvd
      (by simpa using Nat.pow_dvd_pow 3 (show 1≤a from Nat.succ_pos _))
    omega
  have cop : q.Coprime D := by
    have u : EqMod q (D+3^a) 1 := by rw [eq,Nat.pow_mul]; exact (multiple hj m).weaken (Nat.dvd_mul_right ..)
    have z : EqMod q (3^a) 3 := by
      unfold a
      rw [Nat.pow_succ,Nat.pow_mul]
      simpa using (multiple hi (count (true::w))).mul (EqMod.refl 3)
    have f : EqMod q (D+3) 1 := ((EqMod.refl D).add z.symm).trans u
    have g : q∣D+2 := by simpa using (EqMod.diff (by omega : 1≤D+3)).mp f
    have d := Nat.dvd_sub (Nat.dvd_trans (Nat.gcd_dvd_left q D) g) (Nat.gcd_dvd_right q D)
    exact (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left q D) two).eq_one_of_dvd (by simpa using d)
  obtain ⟨b,x,lb,ob,db,px,cx,r⟩ := normalize pc od B (by omega : B*C<D)
  have lx : L<x := by
    let g := C.gcd D
    have dg : g ∣ D := Nat.gcd_dvd_right ..
    have ec : EqMod g (D+3^a) 1 := by
      rw [eq,Nat.pow_mul]
      exact (multiple hj m).weaken (Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_mul_left ..))
    have eg : EqMod g (3^a) 1 := by
      unfold EqMod at *
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dg,Nat.zero_add,Nat.mod_mod] at ec
      exact ec
    have pa : 1<3^a := by
      have := Nat.pow_le_pow_right (by decide : 0<3) (show 1≤a from Nat.succ_pos _)
      omega
    have m1 := Nat.le_of_dvd (Nat.sub_pos_of_lt pa) ((EqMod.diff (Nat.le_of_lt pa)).mp eg)
    have dv : b ∣ D := db
    obtain ⟨k,ek⟩ := dv
    rw [ek,Nat.mul_assoc] at r
    have ex := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_le_of_lt (Nat.zero_le _) lb) r
    have kg : k ∣ g := Nat.dvd_gcd ⟨x,ex.symm⟩ ⟨b,by rw [ek,Nat.mul_comm]⟩
    have kl := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left D pc) kg
    apply Classical.byContradiction
    intro no
    have ge := Nat.mul_le_mul (show k≤3^a by omega) (show x≤L by omega)
    rw [ex,Nat.mul_comm] at ge
    omega
  let n := t-v.length
  let tail := List.replicate gap false ++ padword
  refine ⟨b,x,tail,n,Nat.lt_of_le_of_lt (Nat.le_add_left ..) lb,ob,
    fun z => md (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero z) db)),
    Nat.Coprime.coprime_dvd_right db cop,lx,cx,?_,?_⟩
  · have ev : v=true::(w++tail) := by simp [v,u,tail]
    unfold B at lb
    rw [ev,List.length_cons,Nat.pow_succ',Nat.mul_assoc] at lb
    omega
  rw [show true :: ((w++tail) ++ List.replicate n false)=v ++ List.replicate n false by
    simp [v,u,tail]]
  apply realize ob
  change 2^(v ++ List.replicate n false).length*x = _
  rw [(zeros n v).1,(zeros n v).2,ca,List.length_append,List.length_replicate,
    show v.length+n=t by unfold n; exact Nat.add_sub_of_le (Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_left ..)) mt),← eq,Nat.add_mul,r,Nat.add_comm]


def runB (b x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => runB b (stepB b x) n

private theorem floor_bound {b y L : Nat} (n : Nat) (w : List Bool) (x : Nat)
    (large : 2^w.length*(L+1) ≤ x)
    (h : trace b x (w ++ List.replicate n false) y)
    (k : Nat) (future : ∀ i≤k, L<runB b y i) : L<runB b x k := by
  induction w generalizing x k with
  | nil =>
    simp only [List.nil_append] at h
    clear large
    induction n generalizing x k with
    | zero =>
      change x=y at h
      rw [h]; exact future _ (Nat.le_refl _)
    | succ n ih =>
      rw [List.replicate_succ,trace] at h
      cases k with
      | zero =>
        have r := ih _ h.2 0 future
        simp only [runB,stepB,show x%2=0 from h.1,ite_true] at r
        simp only [runB]; omega
      | succ k =>
        exact ih _ h.2 k (fun i l => future i (by omega))
  | cons a w ih =>
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc] at large
    rw [List.cons_append,trace] at h
    cases k with
    | zero =>
      have := Nat.le_mul_of_pos_left (L+1) (show 0<2^w.length from Nat.pow_pos (by decide))
      simp only [runB]; omega
    | succ k =>
      exact ih _ (by unfold stepB; split <;> omega) h.2 k (fun i l => future i (by omega))

theorem returns {b x y : Nat} (w : List Bool) (h : trace b x w y) :
    runB b x w.length=y := by
  induction w generalizing x with
  | nil => exact h
  | cons a w ih => exact ih h.2

/-- One primitive positive cycle above any cutoff can contain an
arbitrary prescribed word, even if b must avoid a fixed modulus. -/
theorem periodic (w : List Bool) (q L : Nat) (pq : 0<q) (cq : q.Coprime 6) :
    ∃ b x : Nat, ∃ tail : List Bool, L<b ∧ b%2=1 ∧ b%3≠0 ∧ q.Coprime b ∧
      x.Coprime b ∧ trace b x (true :: (w++tail)) x ∧
      runB b x (1+w.length+tail.length)=x ∧ ∀ k, L<runB b x k := by
  obtain ⟨b,x,u,n,large,o,m,c,l,p,d,h⟩ := construct w q L pq cq
  refine ⟨b,x,u ++ List.replicate n false,large,o,m,c,p,?_,?_,?_⟩
  · rw [← List.append_assoc]; exact h
  · have := returns _ h
    simp only [List.length_cons,List.length_append] at this ⊢
    rw [show 1+w.length+(u.length+(List.replicate n false).length) = w.length+u.length+(List.replicate n false).length+1 by omega]; exact this
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact l
    | succ k =>
      rw [trace] at h
      exact floor_bound n (w++u) (stepB b x) (Nat.le_trans d
        (by unfold stepB; rw [show x%2=1 from h.1]; simp; omega)) h.2 k
        (fun i a => ih i (by omega))

end Collatz.Family
