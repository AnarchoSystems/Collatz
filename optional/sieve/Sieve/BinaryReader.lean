import Std

namespace Collatz.Polymaps.BinaryReader

variable {P p x y a b k w d : Nat}

def unit (P x : Nat) := 1 + 2*P*(x/4)

def read (P x : Nat) := x * unit P x

/-- A register contains k when exactly k copies of p divide x. -/
def Register (p k x : Nat) := ∃ u, x = p^k*u ∧ u%p ≠ 0

theorem unit_mod (hp : 1 < p) (h : p ∣ P) : unit P x % p = 1 := by
  obtain ⟨z,rfl⟩ := h
  unfold unit
  rw [show 2*(p*z)*(x/4) = p*(2*z*(x/4)) by ac_rfl,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hp

theorem preserve (hp : 1 < p) (h : p ∣ P) (r : Register p k y) :
    Register p k (y * unit P x) := by
  obtain ⟨u,rfl,hu⟩ := r
  refine ⟨u * unit P x,Nat.mul_assoc _ _ _,?_⟩
  rw [Nat.mul_mod,unit_mod hp h,Nat.mul_one,Nat.mod_mod]
  exact hu

/-- The fuel base p is among the factors of P. -/
theorem fuel (hp : 1 < p) (h : p ∣ P) (r : Register p (k+1) x) :
    Register p k (read P x / p) := by
  obtain ⟨u,e,hu⟩ := r
  have g : x = p*(p^k*u) := by rw [e,Nat.pow_succ',Nat.mul_assoc]
  have z : read P x / p = p^k*u * unit P x := by
    unfold read
    rw [g,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega : 0 < p)]
  rw [z]
  exact preserve hp h ⟨u,rfl,hu⟩

private theorem odd_mul (ha : a%2 = 1) (hb : b%2 = 1) : a*b%2 = 1 := by
  rw [Nat.mul_mod,ha,hb]

theorem difference (op : P%2 = 1) (ox : x%2 = 1) (e : y = x+4*d) :
    read P y = read P x + 2*d*(2*unit P x + P*y) ∧
    (2*unit P x + P*y)%2 = 1 := by
  have v : unit P y = unit P x + 2*P*d := by
    unfold unit
    rw [show y/4 = x/4+d by omega,Nat.mul_add,Nat.add_assoc]
  refine ⟨?_,?_⟩
  · unfold read
    rw [v,Nat.mul_add y,e,Nat.add_mul x,Nat.add_assoc,Nat.mul_add (2*d)]
    rw [show (4:Nat) = 2*2 by decide]
    ac_rfl
  have h := odd_mul op (show y%2 = 1 by omega)
  omega


private theorem cancel (ob : b%2 = 1) (ow : w%2 = 1)
    (e : b*x = 2^k*w) : ∃ v, x = 2^k*v ∧ v%2 = 1 := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at e
    refine ⟨x,by rw [Nat.pow_zero,Nat.one_mul],?_⟩
    rw [← e,Nat.mul_mod,ob,Nat.one_mul,Nat.mod_mod] at ow
    exact ow
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    have z : b*x%2 = 0 := by rw [e]; omega
    rw [Nat.mul_mod,ob,Nat.one_mul,Nat.mod_mod] at z
    have u : x = 2*(x/2) := by omega
    have f : b*(x/2) = 2^k*w := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [Nat.mul_left_comm,← u,e]
    obtain ⟨v,l,g⟩ := ih f
    exact ⟨v,by rw [Nat.pow_succ',Nat.mul_assoc,← l,← u],g⟩

private theorem next_gap {s t : Nat} (op : P%2 = 1) (ox : x%2 = 1)
    (oa : a%2 = 1) (ob : b%2 = 1) (ow : w%2 = 1)
    (gap : y = x + 2^(k+2)*w)
    (l : b*s = a*read P x) (r : b*t = a*read P y) :
    ∃ v, t = s + 2^(k+1)*v ∧ v%2 = 1 := by
  have e : y = x + 4*(2^k*w) := by
    rw [gap,Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc]
  obtain ⟨f,g⟩ := difference op ox e
  have h : b*t = b*s + 2^(k+1)*(a*w*(2*unit P x + P*y)) := by
    rw [r,l,f,Nat.mul_add a,Nat.pow_succ']
    ac_rfl
  have cmp : s ≤ t := Nat.le_of_mul_le_mul_left (by omega : b*s ≤ b*t) (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le cmp
  rw [Nat.mul_add b] at h
  obtain ⟨v,u,o⟩ := cancel ob (odd_mul (odd_mul oa ow) g) (Nat.add_left_cancel h)
  exact ⟨v,by rw [u],o⟩

/-- Two trajectories use the same odd rational update after matching reads.
The actual numerator and denominator may vary with the earlier digits. -/
def Coupled (P : Nat) (X Y : Nat → Nat) (k : Nat) :=
  ∀ i, i < k → (∀ j, j ≤ i → X j % 4 = Y j % 4) →
    ∃ a b, a%2 = 1 ∧ b%2 = 1 ∧ b*X (i+1) = a*read P (X i) ∧
      b*Y (i+1) = a*read P (Y i)

theorem split {X Y : Nat → Nat} (op : P%2 = 1) (ox : ∀ i, X i % 2 = 1)
    (coupled : Coupled P X Y k) (ow : w%2 = 1)
    (gap : Y 0 = X 0 + 2^(k+1)*w) :
    (∀ i, i < k → X i % 4 = Y i % 4) ∧ X k % 4 ≠ Y k % 4 := by
  induction k generalizing X Y w with
  | zero =>
    rw [Nat.pow_one] at gap
    exact ⟨fun i l => False.elim (by omega),by omega⟩
  | succ k ih =>
    have eq : X 0 % 4 = Y 0 % 4 := by
      rw [gap,show k+1+1 = k+2 by omega,Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc]
      omega
    obtain ⟨a,b,oa,ob,l,r⟩ := coupled 0 (by omega) (fun j u => by rw [show j = 0 by omega]; exact eq)
    obtain ⟨v,f,g⟩ := next_gap op (ox 0) oa ob ow gap l r
    have tail : Coupled P (fun i => X (i+1)) (fun i => Y (i+1)) k := by
      intro i l prefixEq
      apply coupled (i+1) (by omega)
      intro j u
      by_cases z : j = 0
      · rwa [z]
      have h : X (j-1+1)%4 = Y (j-1+1)%4 := prefixEq (j-1) (by omega)
      rw [show j-1+1 = j by omega] at h
      exact h
    obtain ⟨pre,last⟩ := ih (X:=fun i => X (i+1)) (Y:=fun i => Y (i+1))
      (fun i => ox _) tail g f
    refine ⟨?_,last⟩
    intro i u
    by_cases z : i = 0
    · rwa [z]
    have h := pre (i-1) (by omega)
    rw [show i-1+1 = i by omega] at h
    exact h


theorem example_read :
    read 15 3 / 3 = 1 ∧ read 15 63 / 3 = 9471 ∧
    3%4 = 63%4 ∧ 1%4 ≠ 9471%4 := by
  decide

end Collatz.Polymaps.BinaryReader
