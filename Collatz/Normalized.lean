import Collatz.Family
import Collatz.Powers

namespace Collatz.Family
open Windows Progressions

private theorem scale (B m : Nat) (p : 0<B) (u : 0<m) :
    ∃ t a D : Nat, m≤a ∧ m+a≤t ∧ m≤D ∧ 2^t=3^a+D ∧ B*D≤3^a := by
  obtain ⟨e,j,h,g⟩ := ratio (2*B*m)
  have je : j<e := by
    apply Nat.lt_of_not_ge
    intro w
    exact Nat.not_le_of_lt h (Nat.le_trans (Nat.pow_le_pow_right (by decide) w)
      (Nat.pow_le_pow_left (by decide : 2≤3) _))
  have jp : 0<j := by
    cases j with
    | zero =>
      unfold Close at g
      rw [Nat.pow_zero,Nat.mul_one] at g
      have := Nat.mul_le_mul_left (2*B*m) (show 2≤2^e by simpa using Nat.pow_le_pow_right (by decide : 0<2) je)
      have := Nat.le_mul_of_pos_right (2*B) u
      omega
    | succ j => omega
  have k := NearReturn.repeat_close p u g
  unfold Close at k
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.succ_mul] at k
  have lower (r : Nat) : (3^j)^r+r ≤ (2^e)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have y := Nat.mul_le_mul ih (show 3^j+1≤2^e from h)
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one] at y
      have := Nat.le_mul_of_pos_right r (show 0<3^j+1 from Nat.succ_pos _)
      have : 0<(3^j)^r := Nat.pow_pos (Nat.pow_pos (by decide))
      rw [Nat.pow_succ,Nat.pow_succ]
      omega
  have d := lower m
  rw [← Nat.pow_mul,← Nat.pow_mul] at d
  have z := Nat.mul_le_mul_right m je
  rw [Nat.succ_mul] at z
  refine ⟨e*m,j*m,2^(e*m)-3^(j*m),Nat.le_mul_of_pos_left _ jp,by omega,by omega,by omega,?_⟩
  rw [Nat.mul_sub,Nat.sub_le_iff_le_add,Nat.add_comm]; exact k

private theorem swap (v : List Bool) :
    count (v++[true,false])=count v+1 ∧ count (v++[false,true])=count v+1 ∧
    correction (v++[false,true])=correction (v++[true,false])+2^v.length := by
  induction v with
  | nil => decide
  | cons h v ih =>
    simp only [List.cons_append,List.length_cons,count,correction,ih.1,ih.2.1,ih.2.2,
      Nat.pow_succ']
    rw [Nat.mul_add]; omega

private theorem choose_word (w : List Bool) (t a D L : Nat)
    (pa : count w<a) (pt : w.length+a+2≤t) (big : L*L<D)
    (eq : 2^t=3^a+D) :
    ∃ b x : Nat, ∃ u : List Bool, L<b ∧ b%2=1 ∧ b%3≠0 ∧ x.Coprime b ∧
      (w++u).length=t ∧ count (w++u)=a ∧ trace b x (w++u) x := by
  let i := a-count w-1
  let j := t-w.length-i-2
  let z := List.replicate i true ++ List.replicate j false
  let v := w++z
  have cv : count v+1=a := by
    unfold v z
    rw [← List.append_assoc,(zeros ..).1,pad]
    unfold i; omega
  have ev : v.length+2=t := by
    simp [v,z]; unfold j i; omega
  have p := swap v
  have od : D%2=1 := by
    have := odd_pow a
    have e : 2^t%2=0 := Nat.mod_eq_zero_of_dvd
      (by simpa using Nat.pow_dvd_pow 2 (show 1≤t by omega))
    omega
  have md : D%3≠0 := by
    have := pow_unit t
    have e : 3^a%3=0 := Nat.mod_eq_zero_of_dvd
      (by simpa using Nat.pow_dvd_pow 3 (show 1≤a by omega))
    omega
  have one (l : List Bool) (lc : count (v++l)=a) (ll : l.length=2) :
      ∃ b x, 0<b ∧ b%2=1 ∧ b%3≠0 ∧ x.Coprime b ∧ D*x=b*correction (v++l) ∧
        (v++l).length=t ∧ count (v++l)=a ∧ trace b x (v++l) x := by
    obtain ⟨b,x,h,o,d,_,c,r⟩ := normalize (positive _ (show 0<count (v++l) by omega))
      od 0 (by rw [Nat.zero_mul]; omega)
    have len : (v++l).length=t := by rw [List.length_append,ll,ev]
    refine ⟨b,x,h,o,fun m => md (Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero m) d)),c,r,len,lc,realize o _ _ _ ?_⟩
    rw [len,lc,eq,Nat.add_mul,r]
  obtain ⟨b,x,h,o,m,c,r,f⟩ := one [true,false] (p.1.trans cv) rfl
  obtain ⟨d,y,k,u,n,e,s,g⟩ := one [false,true] (p.2.1.trans cv) rfl
  by_cases a1 : L<b
  · exact ⟨b,x,z++[true,false],a1,o,m,c,by rw [← List.append_assoc]; exact f⟩
  refine ⟨d,y,z++[false,true],?_,u,n,e,by rw [← List.append_assoc]; exact g⟩
  have dv : D ∣ 2^v.length*(b*d) := by
    have l1 : D ∣ D*y*b := Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
    have l2 : D ∣ D*x*d := Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
    rw [s,p.2.2,Nat.mul_add,Nat.add_mul] at l1
    rw [r,show b*correction (v++[true,false])*d=d*correction (v++[true,false])*b by ac_rfl] at l2
    rw [show 2^v.length*(b*d)=d*2^v.length*b by ac_rfl]
    simpa using Nat.dvd_sub l1 l2
  have l := Nat.le_of_dvd (Nat.mul_pos h k) (((unit2 od).pow_right _).dvd_of_dvd_mul_left dv)
  apply Nat.lt_of_not_ge
  intro no
  exact Nat.not_le_of_lt big (Nat.le_trans l (Nat.mul_le_mul (Nat.le_of_not_gt a1) no))

theorem affine_trace {b x y : Nat} (o : b%2=1) (w : List Bool) (h : trace b x w y) :
    2^w.length*y = 3^count w*x+b*correction w := by
  induction w generalizing x with
  | nil => simp [count,correction,show x=y from h]
  | cons a w ih =>
    rw [trace] at h
    have e : 2*stepB b x=3^a.toNat*x+b*a.toNat := by
      unfold stepB
      have := h.1
      cases a <;> simp at this ⊢ <;> split <;> omega
    rw [List.length_cons,Nat.pow_succ',Nat.mul_assoc,ih h.2,Nat.mul_add,
      Nat.mul_left_comm 2 (3^count w),e,Nat.mul_add (3^count w),
      count,correction,Nat.pow_add,Nat.mul_add b]
    ac_rfl

private theorem floor_cycle {b x L : Nat} (o : b%2=1) (pb : 0<b)
    (w : List Bool) (p : 0<count w) (h : trace b x w x)
    (small : (3*L+1)*2^w.length ≤ (3*L+2)*3^count w) :
    L*b < x := by
  have g : 3^count w ≤ 3*correction w := by
    clear h small
    induction w with
    | nil => contradiction
    | cons a w ih =>
      cases a with
      | false =>
        simp [count] at p
        simp [count,correction]
        have := ih p
        omega
      | true =>
        simp only [count,correction,Bool.toNat_true,Nat.pow_add,Nat.pow_one,Nat.one_mul]
        omega
  have z := Nat.mul_le_mul_right x small
  rw [Nat.mul_assoc,affine_trace o w h,Nat.mul_add (3*L+1),Nat.mul_assoc (3*L+2),
    show 3*L+2=3*L+1+1 by omega,Nat.succ_mul (3*L+1)] at z
  have f := Nat.mul_le_mul_left (L*b) g
  rw [show L*b*(3*correction w)=3*L*(b*correction w) by ac_rfl,
    Nat.mul_comm (L*b)] at f
  have := Nat.mul_pos pb (positive _ p)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^count w)
  rw [Nat.succ_mul (3*L) (b*correction w)] at z
  omega

private theorem append_bit {b x y z : Nat} {h : Bool} (w : List Bool)
    (p : trace b x w y) (a : y%2=h.toNat) (e : stepB b y=z) :
    trace b x (w++[h]) z ∧ count (w++[h])=count w+h.toNat := by
  induction w generalizing x with
  | nil =>
    change x=y at p
    subst x
    exact ⟨⟨a,e⟩,by simp [count]⟩
  | cons l w ih =>
    obtain ⟨r,s⟩ := ih p.2
    exact ⟨⟨p.1,r⟩,by rw [List.cons_append,count,s,count,Nat.add_assoc]⟩

/-- Every point of a return lies above L b once 2^t/3^a ≤ (3L+2)/(3L+1). -/
theorem high_cycle {b x L : Nat} (o : b%2=1) (pb : 0<b) (w : List Bool) (p : 0<count w)
    (h : trace b x w x) (small : (3*L+1)*2^w.length ≤ (3*L+2)*3^count w) :
    ∀ k, L*b < runB b x k := by
  intro k
  suffices ∃ v, List.length v=w.length ∧ count v=count w ∧ trace b (runB b x k) v (runB b x k) by
    obtain ⟨v,r,s,f⟩ := this
    exact floor_cycle o pb v (by omega) f (by rwa [r,s])
  induction k with
  | zero => exact ⟨_,rfl,rfl,h⟩
  | succ k ih =>
    obtain ⟨v,r,s,f⟩ := ih
    cases v with
    | nil => simp [count] at s; omega
    | cons j v =>
      have next (y : Nat) (i : Nat) : runB b y (i+1)=stepB b (runB b y i) := by
        induction i generalizing y with
        | zero => rfl
        | succ i ih => exact ih _
      rw [next]
      obtain ⟨a1,a2⟩ := append_bit (h:=j) v f.2 f.1 rfl
      rw [count] at s
      exact ⟨_,by simpa using r,by omega,a1⟩

theorem normalized (w : List Bool) (L : Nat) :
    ∃ b x : Nat, ∃ tail : List Bool, L<b ∧ b%2=1 ∧ b%3≠0 ∧ x.Coprime b ∧
      trace b x (w++tail) x ∧ 0<(w++tail).length ∧
      runB b x (w++tail).length=x ∧ ∀ k, L*b<runB b x k := by
  let m := L*L+w.length+count w+2
  obtain ⟨t,a,D,p,u,h,e,g⟩ := scale (3*L+1) m (Nat.succ_pos _) (by unfold m; omega)
  unfold m at p u h
  obtain ⟨b,x,z,l,o,n,c,len,num,tr⟩ := choose_word w t a D L
    (by omega) (by omega) (by omega) e
  refine ⟨b,x,z,l,o,n,c,tr,by omega,returns _ tr,?_⟩
  have small : (3*L+1)*2^t ≤ (3*L+2)*3^a := by
    rw [e,Nat.mul_add,show 3*L+2=3*L+1+1 by omega,Nat.succ_mul (3*L+1)]
    omega
  intro k
  suffices ∃ v, List.length v=t ∧ count v=a ∧ trace b (runB b x k) v (runB b x k) by
    obtain ⟨v,r,s,f⟩ := this
    exact floor_cycle o (by omega) v (by omega) f (by rwa [r,s])
  induction k with
  | zero => exact ⟨_,len,num,tr⟩
  | succ k ih =>
    obtain ⟨v,r,s,f⟩ := ih
    cases v with
    | nil => simp at r; omega
    | cons j v =>
      have next (y : Nat) (i : Nat) : runB b y (i+1)=stepB b (runB b y i) := by
        induction i generalizing y with
        | zero => rfl
        | succ i ih => exact ih _
      rw [next]
      obtain ⟨a1,a2⟩ := append_bit (h:=j) v f.2 f.1 rfl
      rw [count] at s
      exact ⟨_,by simpa using r,by omega,a1⟩


/-- The translation is exactly the reduced denominator. -/
theorem denominator {b x D : Nat} (pd : 0<D) (o : b%2=1) (c : x.Coprime b)
    (w : List Bool) (e : 2^w.length=3^count w+D) (h : trace b x w x) :
    ∀ m : Nat, D ∣ m*correction w ↔ b ∣ m := by
  have a := affine_trace o w h
  rw [e,Nat.add_mul] at a
  have r : D*x=b*correction w := Nat.add_left_cancel a
  intro m
  constructor
  · intro hm
    have d : b ∣ D := c.symm.dvd_of_dvd_mul_right
      (by rw [r]; exact Nat.dvd_mul_right ..)
    obtain ⟨k,eq⟩ := d
    rw [eq,Nat.mul_assoc] at r
    have z := Nat.eq_of_mul_eq_mul_left (show 0<b by omega) r
    rw [eq,← z,Nat.mul_left_comm] at hm
    exact c.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left
      (Nat.pos_of_mul_pos_left (show 0<b*k by rwa [← eq]))
      (by rw [Nat.mul_comm k b]; exact hm))
  · rintro ⟨j,rfl⟩
    rw [Nat.mul_right_comm,← r,Nat.mul_assoc]
    exact Nat.dvd_mul_right ..


def lap (b x t : Nat) := (List.range (t+1)).map (runB b x)

theorem examples :
    lap 5 1 3 = [1,4,2,1] ∧
    lap 5 23 5 = [23,37,58,29,46,23] ∧
    lap 13 319 8 = [319,485,734,367,557,842,421,638,319] := by
  decide

end Collatz.Family
