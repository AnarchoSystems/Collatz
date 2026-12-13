import Collatz.polymaps.Linear

namespace Collatz.Polymaps

/-- Szalay, Indagationes Mathematicae 13 (2002), Theorem 1.
An explicit input, including both sporadic solutions. -/
def Szalay : Prop :=
  ∀ n m z : Nat, 0<m → m≤n → 0<z → 2^n+2^m+1=z^2 →
    (∃ t, 1≤t ∧ n=2*t ∧ m=t+1 ∧ z=2^t+1) ∨
    (n=5 ∧ m=4 ∧ z=7) ∨ (n=9 ∧ m=4 ∧ z=23)

namespace ThreeBits

variable {a x d : Nat}

def h (a x : Nat) := (a*x-1)/2
def safe (a x : Nat) := if x=1 then 1 else h a x

private theorem eqn (ha : a%2=1) (o : d%2=1) :
    a*d = 2*h a d + 1 := by
  have := mul_odd ha o
  unfold h
  omega

private theorem positive (ha : a%2=1) : Pos (safe a) := by
  intro d o
  unfold safe
  split
  · decide
  · have := Nat.le_mul_of_pos_left d (show 0<a by omega)
    have := eqn ha o
    omega

private theorem square (u w v n : Nat) (e : u=2^w*v)
    (l : (2*u+1)*v=2^(n+1)+1) :
    2^((w+3)+(n+1))+2^(w+3)+1 = (4*u+1)^2 := by
  rw [Nat.pow_add,← Nat.mul_succ,Nat.succ_eq_add_one,← l,Nat.pow_add,
    show (2:Nat)^3=8 by decide,
    show 2^w*8*((2*u+1)*v)=(2^w*v)*(8*(2*u+1)) by ac_rfl,← e]
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  grind

theorem preimage (sz : Szalay) (ha : a%2=1) (o : d%2=1)
    (hit : oddPart (safe a (d * oddPart (safe a d)))=1) :
    oddPart (safe a d)=1 := by
  by_cases one : d=1
  · simp [one,safe,oddPart_odd (show 1%2=1 by decide)]
  obtain ⟨w,e,ov⟩ := decomp _ (positive ha d o)
  let v := oddPart (safe a d)
  have ov' : v%2=1 := ov
  have po := mul_odd o ov'
  have l : d*v≠1 := by have := Nat.le_mul_of_pos_right d (show 0<v by omega); omega
  obtain ⟨n,f⟩ := oddPart_eq_one (positive ha _ po) hit
  rw [safe,ite_eq_right l] at f
  have a1 := eqn ha o
  conv at e => lhs; rw [safe,ite_eq_right one]
  rw [safe,ite_eq_right one]
  change h a d=2^w*v at e
  have a2 := eqn ha po
  rw [← Nat.mul_assoc,a1,f,← Nat.pow_succ'] at a2
  have sq := square _ _ _ _ e a2
  rcases sz _ _ _ (by omega) (by omega) (by omega) sq with ⟨t,_,_,m,z⟩|bad|bad
  · have u : h a d=2^w := by
      rw [show t=w+2 by omega,Nat.pow_add,show (2:Nat)^2=4 by decide] at z
      omega
    rw [u,oddPart_two_pow]
  · omega
  · omega

private theorem agree (ne : oddPart x ≠ 1) (a n : Nat) :
    orbit (h a) x n = orbit (safe a) x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have dv : oddPart x ∣ oddPart (orbit (h a) x n) :=
      chain_orbit (h a) x 0 n (Nat.zero_le _)
    have m : orbit (h a) x n ≠ 1 := by
      intro e
      rw [e,oddPart_odd (show 1%2=1 by decide)] at dv
      exact ne (Nat.dvd_one.mp dv)
    rw [orbit,orbit,← ih,T,T,safe,ite_eq_right m]

private theorem at_one (ok : a=1 ∨ a=3) (pos : 0<x) (one : oddPart x=1) :
    ∃ n p, 0<p ∧ orbit (h a) x (n+p) = orbit (h a) x n := by
  obtain ⟨e,he⟩ := oddPart_eq_one pos one
  have reached : orbit (h a) x e=1 := by
    conv => lhs; arg 2; rw [he,← Nat.mul_one (2^e)]
    exact halvings _ _ _
  refine ⟨e+1,1,by decide,?_⟩
  rw [orbit,orbit,reached]
  rcases ok with rfl|rfl <;> decide

/-- For P(k)=(2k+1)k and P(k)=(2k+1)(3k+1), the odd part of the
starting value decides eventual periodicity. The first map sends
1 to 0 and the second fixes 1. Both fix 0. -/
theorem classification (sz : Szalay) (ok : a=1 ∨ a=3) (x : Nat) :
    (∃ n p, 0<p ∧ orbit (h a) x (n+p)=orbit (h a) x n) ↔
      x=0 ∨ oddPart x=1 ∨ oddPart (h a (oddPart x))=1 := by
  by_cases z : x=0
  · subst x
    exact ⟨fun _ => .inl rfl,fun _ => ⟨0,1,by decide,by simp [orbit,T]⟩⟩
  have pos : 0<x := by omega
  by_cases one : oddPart x=1
  · exact ⟨fun _ => .inr (.inl one),fun _ => at_one ok pos one⟩
  have ha : a%2=1 := by omega
  have pre (d : Nat) (o : d%2=1) (ne : oddPart (safe a d)≠1)
      (hit : oddPart (safe a (cstep (safe a) d))=1) : d≤0 :=
    (ne (preimage sz ha o hit)).elim
  simp only [agree one, z, one, false_or]
  rw [← decidePre_correct (positive ha) pre pos]
  unfold decidePre preSearch
  have b := oddPart_pos pos
  by_cases e : oddPart (h a (oddPart x))=1
  · simp [safe,one,e]
  · simp [safe,one,e]; omega

end ThreeBits
end Collatz.Polymaps
