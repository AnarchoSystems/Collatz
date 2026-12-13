import Std

/-! The four marked lines X,Y,Z,X+Y+Z in the projective plane.
In the exceptional polynomial use coordinates X, U=X+Y, W=X+Y+Z. -/
namespace Collatz.Plane

structure Term where
  l : Nat
  i : Nat
  j : Nat
  v : Nat
  c : Int

def eval (X U W : Nat) (m : Term) : Int :=
  2^m.v * m.c * X^m.l * U^m.i * W^m.j

def Exceptional (N X U W : Nat) : Prop :=
  ∃ ms : List Term, ms ≠ [] ∧
    (∀ m ∈ ms, m.i ≤ N ∧ m.j ≤ N ∧ m.v ≤ N ∧ m.c%2=1) ∧
    ms.Pairwise (fun m n => m.i ≠ n.i ∨ m.j ≠ n.j) ∧
    (ms.map (eval X U W)).sum = 0

/-- A consequence of the proposed truncated height inequality.
G covers the common divisor. R covers all prime factors. Both must be
positive: until 2026-12-13 they were not required to be, and G=R=0 made
the first alternative false for all inputs, which with suitable 2-adic
orders of X+Y and X+Y+Z (odd X, orders e<e' both far above N) also
defeats the exceptional alternative. That version was refutable. -/
def Vojta : Prop :=
  ∀ q : Nat, 0<q → ∃ B N : Nat, ∀ X Y Z G R k : Nat,
    0<X → 0<Y → 0<Z → 0<G → 0<R → X.gcd Z ∣ G →
    X*Y*Z*(X+Y+Z) ∣ R^k →
    (X+Y+Z)^q ≤ B*(G*R)^(q+1) ∨ Exceptional N X (X+Y) (X+Y+Z)

def Order (a : Int) (k : Nat) := ∃ b : Int, b%2=1 ∧ a=2^k*b

theorem Order.mul {a b : Int} {r s : Nat} (h : Order a r) (g : Order b s) :
    Order (a*b) (r+s) := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨y,q,rfl⟩ := g
  exact ⟨x*y,by rw [Int.mul_emod,p,q]; decide,by rw [Int.pow_add]; ac_rfl⟩

theorem Order.pow {a : Int} {r : Nat} (h : Order a r) (k : Nat) :
    Order (a^k) (k*r) := by
  induction k with
  | zero => exact ⟨1,rfl,by simp⟩
  | succ k ih => rw [Int.pow_succ,Nat.succ_mul]; exact ih.mul h

theorem Order.add {a b : Int} {r s : Nat} (h : Order a r) (g : Order b s)
    (lt : r<s) : Order (a+b) r := by
  obtain ⟨x,p,rfl⟩ := h
  obtain ⟨y,_,rfl⟩ := g
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt
  refine ⟨x+2*(2^d*y),by omega,?_⟩
  rw [Int.mul_add,Int.pow_add,Int.pow_succ,Int.mul_assoc,Int.mul_assoc]

def level (s t : Nat) (m : Term) := m.v + m.i*s + m.j*t

theorem orders {X U W s t : Nat} (x : Order X 0) (u : Order U s) (w : Order W t)
    (m : Term) (p : m.c%2=1) : Order (eval X U W m) (level s t m) := by
  have a : Order (2^m.v*m.c) m.v := ⟨_,p,rfl⟩
  have := ((a.mul (x.pow m.l)).mul (u.pow m.i)).mul (w.pow m.j)
  simpa only [eval,level,Nat.mul_zero,Nat.add_zero,Int.natCast_pow] using this

theorem lowest {X U W s t : Nat} (x : Order X 0) (u : Order U s) (w : Order W t)
    (ms : List Term) (ne : ms ≠ []) (p : ∀ m ∈ ms, m.c%2=1)
    (diff : ms.Pairwise (fun m n => level s t m ≠ level s t n)) :
    ∃ m ∈ ms, Order (ms.map (eval X U W)).sum (level s t m) := by
  induction ms with
  | nil => contradiction
  | cons m ms ih =>
    have a := orders x u w m (p m (by simp))
    rw [List.map_cons,List.sum_cons]
    by_cases q : ms=[]
    · subst ms
      exact ⟨m,by simp,by simpa using a⟩
    obtain ⟨d,f⟩ := List.pairwise_cons.mp diff
    obtain ⟨n,l,h⟩ := ih q (fun i j => p i (by simp [j])) f
    have := d n l
    by_cases lt : level s t m < level s t n
    · exact ⟨m,by simp,a.add h lt⟩
    exact ⟨n,by simp [l],by rw [Int.add_comm]; exact h.add a (by omega)⟩

/-- Two distinct monomials must agree in order, confining the cut s
to one of a bounded number of short intervals for fixed t. -/
def Resonant (N s t : Nat) :=
  ∃ i j a b : Nat, i≤N ∧ j≤N ∧ a≤N ∧ b≤N ∧ i≠a ∧
    i*s+j*t ≤ a*s+b*t+N ∧ a*s+b*t ≤ i*s+j*t+N

theorem resonance {X U W N s t : Nat} (x : Order X 0) (u : Order U s) (w : Order W t)
    (big : N<t) (h : Exceptional N X U W) : Resonant N s t := by
  obtain ⟨ms,ne,p,f,z⟩ := h
  apply Classical.byContradiction
  intro no
  have diff : ms.Pairwise (fun m n => level s t m ≠ level s t n) := by
    clear ne z
    induction ms with
    | nil => exact .nil
    | cons m ms ih =>
      obtain ⟨g,b⟩ := List.pairwise_cons.mp f
      refine .cons ?_ (ih (fun i j => p i (by simp [j])) b)
      intro n l eq
      obtain ⟨mi,mj,mv,_⟩ := p m (by simp)
      obtain ⟨ni,nj,nv,_⟩ := p n (by simp [l])
      unfold level at eq
      by_cases same : m.i=n.i
      · have d : m.j ≠ n.j := (g n l).resolve_left (by omega)
        rw [same] at eq
        rcases Nat.lt_or_gt_of_ne d with lt|lt
        · have e := Nat.mul_le_mul_right t lt; rw [Nat.succ_mul] at e; omega
        have e := Nat.mul_le_mul_right t lt; rw [Nat.succ_mul] at e; omega
      exact no ⟨_,_,_,_,mi,mj,ni,nj,same,by omega,by omega⟩
  obtain ⟨m,_,b,r,e⟩ := lowest x u w ms ne (fun i j => (p i j).2.2.2) diff
  rw [z] at e
  exact Int.mul_ne_zero (Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2))) (by omega) e.symm

end Collatz.Plane
