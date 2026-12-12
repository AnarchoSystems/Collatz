import obstructions.neighbors.Meeting

namespace Collatz.Coupling
open Return

def Uniform (C : Nat) :=
  ∀ H x y a b w, a≤b → Fits x y (b-a) w →
    H*miss x y a b (H^2) ≤ 2^(H^2)*(C+w+60*(b-a))

theorem uniform : ∃ C, Uniform C := by
  let R := cutoff
  let D := 2*R^2+3
  let C := 2^D*(expense R D+D)
  refine ⟨1000000000+C+D,fun H x y a b w l f => ?_⟩
  by_cases q : D ≤ H ∧ b-a ≤ H
  · have v := rate (R:=R) (Nat.le_refl _) rfl q.1 (Nat.le_refl C)
      _ _ _ _ _ l q.2 f
    exact Nat.le_trans v (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_comm H]
  exact Nat.mul_le_mul (bounded ..) (by omega)

def blend (t w : Nat) := 97^t*w+67*(100^t-97^t)

theorem cooling {w i j : Nat} (t : Nat) (l : 100*(i+j) ≤ 194*w+400) :
    100*(blend t i + blend t j) ≤ 2*blend (t+1) w := by
  have v := Nat.mul_le_mul_left (97^t) l
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (97^t) 194] at v
  have := Nat.pow_le_pow_left (by decide : 97 ≤ 100) t
  unfold blend
  rw [Nat.pow_succ',Nat.pow_succ 100 t,Nat.mul_assoc 97]
  omega

def cost (C r t d w : Nat) :=
  100^t*(r*C+30*(r^2+d^2+t))+r*blend t w

theorem cost_step {w i j d m n : Nat} (C r t : Nat)
    (l : 100*(i+j) ≤ 194*w+400) (p : m^2+n^2 ≤ 2*(d^2+1)) :
    100*(cost C r t m i+cost C r t n j) ≤ 2*cost C r (t+1) d w := by
  have v := Nat.mul_le_mul_left r (cooling t l)
  rw [Nat.mul_left_comm,Nat.mul_left_comm r 2,Nat.mul_add] at v
  have u := Nat.mul_le_mul_left (100^t)
    (show (r*C+30*(r^2+m^2+t))+(r*C+30*(r^2+n^2+t)) ≤
      2*(r*C+30*(r^2+d^2+(t+1))) by omega)
  rw [Nat.mul_add,Nat.mul_left_comm (100^t) 2] at u
  unfold cost
  rw [Nat.pow_succ 100 t,Nat.mul_right_comm (100^t)]
  omega

def gap (a b : Nat) := (a-b)+(b-a)

theorem spread (a b x y : Nat) (q : a≤b) :
    gap (a+x%2) (b+y%2)^2 + gap (a+(x+3^a)%2) (b+(y+3^b)%2)^2 ≤
      2*((b-a)^2+1) := by
  rw [shift,shift]
  · have aux (i j : Nat) (l : i≤1) (u : j≤1) :
        gap (a+i) (b+j)^2 + gap (a+(1-i)) (b+(1-j))^2 ≤ 2*((b-a)^2+1) := by
      by_cases eq : a=b
      · have f := Nat.pow_le_pow_left (show gap (a+i) (b+j) ≤ 1 by unfold gap; omega) 2
        have g := Nat.pow_le_pow_left (show gap (a+(1-i)) (b+(1-j)) ≤ 1 by unfold gap; omega) 2
        omega
      obtain ⟨d,r⟩ : ∃ d, b-a=d+1 := ⟨b-a-1,by omega⟩
      have e : d^2+(d+2)^2=2*((d+1)^2+1) := by
        simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
      by_cases h : i=j
      · rw [show gap (a+i) (b+j)=b-a by unfold gap; omega,
          show gap (a+(1-i)) (b+(1-j))=b-a by unfold gap; omega]; omega
      by_cases h' : i<j
      · rw [show gap (a+i) (b+j)=d+2 by unfold gap; omega,
          show gap (a+(1-i)) (b+(1-j))=d by unfold gap; omega,r]; omega
      rw [show gap (a+i) (b+j)=d by unfold gap; omega,
        show gap (a+(1-i)) (b+(1-j))=d+2 by unfold gap; omega,r]; omega
    exact aux _ _ (by omega) (by omega)

theorem burn {C : Nat} (u : Uniform C) (H r t x y a b w : Nat)
    (l : a≤b) (f : Fits x y (b-a) w) :
    100^t*(r*H*miss x y a b (H^2+t)) ≤ 2^(H^2+t)*cost C r t (b-a) w := by
  induction t generalizing x y a b w with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero,cost,blend,Nat.sub_self,Nat.mul_zero]
    rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left r (u H x y a b w l f))
    rw [Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    have e : 2*r*(b-a) ≤ r^2+(b-a)^2 := by
      rcases Nat.le_total r (b-a) with h|h
      · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
        rw [hi]
        simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm i r,Nat.mul_assoc]; omega
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le h
      rw [hi]
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm i (b-a),Nat.mul_assoc]; omega
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm r 60]
    rw [Nat.mul_assoc 2] at e
    omega
  | succ t ih =>
    let k := H^2+t
    have paid (m n : Nat) (g : Fits m n (b-a) w) :
        ∃ z, z ≤ charge (m%2) w ∧
        100^t*(r*H*miss (step m) (step n) (a+m%2) (b+n%2) k) ≤
          2^k*cost C r t (gap (a+m%2) (b+n%2)) z := by
      by_cases q : a+m%2 ≤ b+n%2
      · rw [show gap (a+m%2) (b+n%2)=b+n%2-(a+m%2) by unfold gap; omega]
        exact ⟨_,Nat.le_refl _,ih _ _ _ _ _ q (step_fit g (by omega))⟩
      rw [show gap (a+m%2) (b+n%2)=a+m%2-(b+n%2) by unfold gap; omega,symm]
      rw [show b-a=0 by omega] at g
      refine ⟨charge (n%2) w,?_,ih _ _ _ _ _ (by omega) (step_fit (flip_fit g) (by omega))⟩
      rw [show n%2=0 by omega,show m%2=1 by omega]; simp [charge]; omega
    have g := shift_fit l f 1
    simp only [Nat.mul_one] at g
    obtain ⟨i,hi,bi⟩ := paid x y f
    obtain ⟨j,hj,bj⟩ := paid _ _ g
    rw [shift] at hj
    have small : 100*(i+j) ≤ 194*w+400 := by
      by_cases q : x%2=0
      · rw [q] at hi hj; simp [charge] at hi hj; omega
      rw [show x%2=1 by omega] at hi hj; simp [charge] at hi hj; omega
    have s := cost_step C r t small (spread a b x y l)
    have z := Nat.add_le_add bi bj
    rw [← Nat.mul_add,← Nat.mul_add,← divide,← Nat.mul_add] at z
    rw [← Nat.add_assoc,Nat.pow_succ' (m:=100),Nat.mul_assoc,Nat.pow_succ 2 k]
    apply Nat.le_trans (Nat.mul_le_mul_left 100 z)
    rw [Nat.mul_left_comm,Nat.mul_assoc (2^k)]
    exact Nat.mul_le_mul_left _ s
