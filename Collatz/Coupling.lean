import Collatz.Translate

/-! Simultaneous control of the slope gap and the offset of two affine
families under a random binary refinement. -/
namespace Collatz.Coupling
open Return

def charge (p w : Nat) := (if p=0 then 71*w else 123*w)/100 + 2

theorem square (p w : Nat) :
    (if p=0 then 1 else 3)*w^2 + 1 ≤ 2*(charge p w)^2 := by
  let c := charge p w
  have v : (if p=0 then 71*w else 123*w)+100 ≤ 100*c := by
    unfold c charge; omega
  have z := Nat.mul_le_mul v v
  change _ ≤ 2*c^2
  by_cases h : p=0 <;> simp only [h,↓reduceIte] at z ⊢ <;> simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at z ⊢ <;>
    simp only [Nat.mul_assoc,Nat.mul_left_comm w 71,Nat.mul_left_comm w 123,
      Nat.mul_left_comm c 100] at z <;> omega

/-- With the smaller slope first, w bounds the square root of the
absolute difference after scaling the larger slope to match. -/
def Fits (x y d w : Nat) :=
  y ≤ 3^d*x+3^d*w^2 ∧ 3^d*x ≤ y+3^d*w^2

theorem shift_fit {x y a b w : Nat} (l : a≤b) (h : Fits x y (b-a) w) (i : Nat) :
    Fits (x+3^a*i) (y+3^b*i) (b-a) w := by
  unfold Fits at *
  rw [Nat.mul_add,← Nat.mul_assoc (3^(b-a)),← Nat.pow_add,Nat.sub_add_cancel l]
  omega

theorem scaled (x : Nat) :
    2*step x = (if x%2=0 then 1 else 3)*x + x%2 := by
  unfold step; split <;> omega

theorem step_fit {x y d w e : Nat} (h : Fits x y d w)
    (eq : d+y%2=e+x%2) : Fits (step x) (step y) e (charge (x%2) w) := by
  let f (z : Nat) := if z%2=0 then 1 else 3
  have pow (z : Nat) : f z = 3^(z%2) := by
    unfold f; split
    · rename_i l; rw [l]
    · rw [show z%2=1 by omega]
  have m : f y*3^d = 3^e*f x := by rw [pow,pow,← Nat.pow_add,← Nat.pow_add, Nat.add_comm,eq]
  have u := Nat.mul_le_mul_left (f y) h.1
  have v := Nat.mul_le_mul_left (f y) h.2
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,m] at u
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,m] at v
  have a := Nat.mul_le_mul_left (3^e) (square (x%2) w)
  change 3^e*(f x*w^2+1) ≤ _ at a
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one,Nat.mul_left_comm (3^e) 2] at a
  have b := congrArg (fun z => 3^e*z) (scaled x)
  change 3^e*(2*step x)=3^e*(f x*x+x%2) at b
  rw [Nat.mul_left_comm,Nat.mul_add,← Nat.mul_assoc (3^e)] at b
  have c : 2*step y=f y*y+y%2 := scaled y
  have l : 3^e*(x%2) ≤ 3^e := by
    simpa using Nat.mul_le_mul_left (3^e) (show x%2 ≤ 1 by omega)
  have := Nat.pow_pos (by decide : 0<3) (n:=e)
  unfold Fits
  omega

def wt (r H d : Nat) := r^d*100^(H-d)
def W := wt 98
def Z := wt 99

theorem wt_next {H d : Nat} (r : Nat) (l : d<H) :
    100*wt r H (d+1)=r*wt r H d := by
  unfold wt
  rw [show H-d=H-(d+1)+1 by omega,Nat.pow_succ',Nat.pow_succ']
  ac_rfl

theorem wt_bound {H d : Nat} (l : d≤H) :
    W H d ≤ Z H d ∧ Z H d ≤ 100^H ∧ d*W H d ≤ 98*Z H d := by
  have a (k : Nat) : k*98^k ≤ 98*99^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := Nat.pow_le_pow_left (by decide : 98≤99) k
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,Nat.succ_mul]
      omega
  unfold W Z wt
  refine ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _),?_,?_⟩
  · have := Nat.mul_le_mul_right (100^(H-d)) (Nat.pow_le_pow_left (by decide : 99≤100) d)
    rwa [← Nat.pow_add,Nat.add_sub_of_le l] at this
  · rw [← Nat.mul_assoc,← Nat.mul_assoc 98]
    exact Nat.mul_le_mul_right _ (a d)

def lag (d x y : Nat) := delay x y (Return.cap d d)

theorem lag_bound (d x y : Nat) : lag d x y ≤ 2*d :=
  Nat.le_trans (spec ..).1 (spec ..).1

def base (H : Nat) := 100^H
def pot (H d x y w : Nat) :=
  1000000000*(base H-Z H d) + W H d*(w+8*lag d x y)

theorem flat {H d x y w i j : Nat} (h : i+j+1 ≤ 2*lag d x y) :
    W H d*(charge 0 w+8*i)+W H d*(charge 1 w+8*j)+2 ≤
    2*(W H d*(w+8*lag d x y)) := by
  have u : charge 0 w+8*i+(charge 1 w+8*j)+2 ≤ 2*(w+8*lag d x y) := by
    simp [charge]; omega
  have v := Nat.mul_le_mul_left (W H d) u
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (W H d) 2] at v
  have : 0 < W H d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  omega

theorem jump {H d : Nat} (l : d+1<H) (x y u v s t w : Nat) :
    pot H (d+2) u v (charge 0 w)+pot H d s t (charge 1 w)+2 ≤
    2*pot H (d+1) x y w := by
  have a : 100*W H (d+2)=98*W H (d+1) := wt_next 98 l
  have b : 100*W H (d+1)=98*W H d := wt_next 98 (by omega)
  have c : 100*Z H (d+2)=99*Z H (d+1) := wt_next 99 l
  have e : 100*Z H (d+1)=99*Z H d := wt_next 99 (by omega)
  obtain ⟨f,g,h⟩ := wt_bound (H:=H) (d:=d+1) (by omega)
  rw [Nat.succ_mul] at h
  have r : 0<W H (d+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have cost : charge 0 w+8*lag (d+2) u v+(charge 1 w+8*lag d s t) ≤
      w*194/100+32*d+36 := by
    have := lag_bound (d+2) u v
    have := lag_bound d s t
    simp [charge]; omega
  let i := charge 0 w+8*lag (d+2) u v
  let j := charge 1 w+8*lag d s t
  have upper : 98*(W H (d+2)*i+W H d*j) ≤ 100*(W H (d+1)*(i+j)) := by
    rw [Nat.mul_add (W H (d+1)),Nat.mul_add,Nat.mul_add 100,
      ← Nat.mul_assoc 98,← Nat.mul_assoc 98,← Nat.mul_assoc 100,← Nat.mul_assoc 100]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have budget := Nat.mul_le_mul_right (W H (d+1))
    (show 100*(i+j) ≤ 194*w+3200*d+3600 by unfold i j; omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_comm (i+j),Nat.mul_comm w] at budget
  have b0 : Z H d ≤ base H := (wt_bound (H:=H) (d:=d) (by omega)).2.1
  unfold base at b0
  unfold pot base
  rw [Nat.mul_add (W H (d+1))]
  change _ + W H (d+2)*i + (_+W H d*j) +2 ≤ _
  omega

def scale (H : Nat) := (4*H+1)*H
def pad (H d x y : Nat) := energy H d + 2*lag d x y
def price (H d x y w : Nat) :=
  pot H d x y w * scale H + pad H d x y * base H

theorem upper (H d x y w : Nat) (p : 0<H) (l : d≤H) :
    price H d x y w ≤ (1000000000+w+22*d)*(scale H*base H) := by
  have f : pot H d x y w ≤ (1000000000+w+16*d)*base H := by
    obtain ⟨a,b,_⟩ := wt_bound l
    have e : W H d ≤ base H := Nat.le_trans a b
    unfold pot
    rw [show 1000000000+w+16*d=1000000000+(w+16*d) by omega,Nat.add_mul,Nat.mul_comm (w+16*d)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..))
      (Nat.mul_le_mul e (by have := lag_bound d x y; omega))
  have g : pad H d x y ≤ 6*d*scale H := by
    have u : H^2-(H-d)^2 ≤ 2*d*H := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_sub_cancel_left,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,
        Nat.pow_two,Nat.mul_comm i d,Nat.mul_add,Nat.mul_assoc,Nat.mul_assoc]
      omega
    have a := Nat.mul_le_mul_left (4*H+1) u
    rw [show (4*H+1)*(2*d*H)=2*d*scale H by unfold scale; ac_rfl] at a
    have e : d ≤ d*scale H := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) p)
    have := lag_bound d x y
    unfold pad energy
    rw [Nat.mul_assoc 2] at a
    rw [Nat.mul_assoc 6]
    omega
  unfold price
  rw [show 1000000000+w+22*d=1000000000+w+16*d+6*d by omega,Nat.add_mul,
    ← Nat.mul_assoc,← Nat.mul_assoc (6*d),Nat.mul_right_comm _ (scale H)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ f) (Nat.mul_le_mul_right _ g)

theorem jump_price {H d : Nat} (l : d+1<H) (x y u v s t w : Nat) :
    price H (d+2) u v (charge 0 w)+price H d s t (charge 1 w)+2*base H ≤
    2*price H (d+1) x y w := by
  have a := jump l x y u v s t w
  have b : pad H (d+2) u v + pad H d s t +2 ≤ 2*pad H (d+1) x y := by
    have c := bend H (d+1) (by omega) l
    rw [Nat.add_sub_cancel,show d+1+1=d+2 by rfl] at c
    have := lag_bound (d+2) u v
    have := lag_bound d s t
    unfold pad
    omega
  have c := Nat.mul_le_mul_right (scale H) a
  have e := Nat.mul_le_mul_right (base H) b
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at c e
  unfold price
  omega

theorem flat_price (H d x y u v s t w : Nat)
    (l : lag d u v + lag d s t + 1 ≤ 2*lag d x y) :
    price H d u v (charge 0 w)+price H d s t (charge 1 w)+2*base H ≤
    2*price H d x y w := by
  have a : pot H d u v (charge 0 w)+pot H d s t (charge 1 w) ≤ 2*pot H d x y w := by
    have := flat (H:=H) (w:=w) l
    unfold pot; omega
  have b : pad H d u v + pad H d s t +2 ≤ 2*pad H d x y := by unfold pad; omega
  have c := Nat.mul_le_mul_right (scale H) a
  have e := Nat.mul_le_mul_right (base H) b
  rw [Nat.add_mul,Nat.mul_assoc 2] at c
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2] at e
  unfold price
  omega

def cutoff : Nat := 100000000000

theorem at_zero (H x y w : Nat) :
    price H 0 x y w = w*(scale H*base H) := by
  have l : lag 0 x y = 0 := by have := lag_bound 0 x y; omega
  simp [price,pot,pad,W,Z,wt,energy,l,base]
  ac_rfl

theorem large {H w i j d e : Nat} (p : 0 < H) (h : cutoff ≤ w)
    (dl : d ≤ 1) (el : e ≤ 1) (x y u v s t : Nat)
    (l : 100*(i+j) ≤ 194*w+400) :
    price H d u v i+price H e s t j+2*base H ≤ 2*price H 0 x y w := by
  have a := upper H d u v i p (by omega)
  have b := upper H e s t j p (by omega)
  have c := Nat.add_le_add a b
  rw [← Nat.add_mul] at c
  have f : base H ≤ scale H*base H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) p)
  rw [at_zero,← Nat.mul_assoc 2 w]
  apply Nat.le_trans (Nat.add_le_add c (Nat.mul_le_mul_left 2 f))
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by unfold cutoff at h; omega)

theorem barrier {H d : Nat} (l : H ≤ d) (x y w : Nat) :
    duration H * base H ≤ price H d x y w := by
  have b : duration H ≤ pad H d x y := by
    unfold pad energy duration
    rw [Nat.sub_eq_zero_of_le l]
    simp
  exact Nat.le_trans (Nat.mul_le_mul_right _ b) (Nat.le_add_left ..)

end Collatz.Coupling
