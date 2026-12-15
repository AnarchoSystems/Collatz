import Collatz.Factors
import Collatz.Normalized

namespace Collatz.FiveBlocks
open Progressions

variable {D A x y u v z w a b c d e f g n : Nat}

private theorem compose (l : D*u = A*x+b) (r : D*v = A*u+c) :
    D^2*v = A^2*x + (A*b+D*c) := by
  rw [Nat.pow_two,Nat.mul_assoc,r,Nat.mul_add,Nat.mul_left_comm D A,l,
    Nat.mul_add,Nat.pow_two,Nat.mul_assoc,Nat.add_assoc]

private theorem same (odd : Nat.Coprime D A) (pos : 0 < D)
    (l : D*u = A*x+b) (r : D*v = A*u+c)
    (s : D*z = A*y+d) (t : D*w = A*z+e)
    (i : b=d) (j : c=e) (lx : x<D^2) (ly : y<D^2) :
    x=y ∧ u=z := by
  have h := compose l r
  have k := compose s t
  rw [← i, ← j] at k
  have residue : EqMod (D^2) (A^2*x+(A*b+D*c)) (A^2*y+(A*b+D*c)) := by
    unfold EqMod
    rw [← h, ← k, Nat.mul_mod_right, Nat.mul_mod_right]
  have eq := residue.cancelAdd.cancelMul (odd.pow 2 2)
  unfold EqMod at eq
  rw [Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at eq
  rw [eq,i] at l
  exact ⟨eq,Nat.eq_of_mul_eq_mul_left pos (l.trans s.symm)⟩

private theorem combine (l : D*u=A*x+b) (r : D*v=A*y+c) :
    D*(u+v)=A*(x+y)+(b+c) := by
  rw [Nat.mul_add,Nat.mul_add A,l,r]
  omega

private theorem patterns : ∀ a b c d e : Bool,
    (a=b ∧ b=c) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=e) ∨
    (b=c ∧ c=d) ∨ (b=d ∧ c=e) ∨ (c=d ∧ d=e) ∨
    (a=b ∧ c=d ∧ e=b) ∨ (a=d ∧ c=b ∧ e=d) := by decide

private theorem letters (p : a=f ∨ a=g) :
    ∃ i : Bool, a = ite (i=true) f g := by
  rcases p with l|r
  · exact ⟨true,l⟩
  exact ⟨false,r⟩

private theorem binary (p : a=f ∨ a=g) (q : b=f ∨ b=g)
    (r : c=f ∨ c=g) (s : d=f ∨ d=g) (t : e=f ∨ e=g) :
    (a=b ∧ b=c) ∨ (a=c ∧ b=d) ∨ (a=d ∧ b=e) ∨
    (b=c ∧ c=d) ∨ (b=d ∧ c=e) ∨ (c=d ∧ d=e) ∨
    (a+c=b+d ∧ b+d=c+e) := by
  obtain ⟨i,rfl⟩ := letters p
  obtain ⟨j,rfl⟩ := letters q
  obtain ⟨k,rfl⟩ := letters r
  obtain ⟨l,rfl⟩ := letters s
  obtain ⟨m,rfl⟩ := letters t
  rcases patterns i j k l m with h|h|h|h|h|h|h|h
  · rw [h.1,h.2]; exact Or.inl ⟨rfl,rfl⟩
  · rw [h.1,h.2]; exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · rw [h.1,h.2]; exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  · rw [h.1,h.2]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · rw [h.1,h.2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  · rw [h.1,h.2]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  · rw [h.1,h.2.1,h.2.2]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,Nat.add_comm _ _⟩)))))
  rw [h.1,h.2.1,h.2.2]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.add_comm _ _,rfl⟩)))))

/-- The arithmetic also applies to abstract affine steps with two corrections. -/
theorem repeat_of_two {x₀ x₁ x₂ x₃ x₄ x₅ : Nat}
    (odd : Nat.Coprime D A) (pos : 0 < D)
    (l₀ : 2*x₀<D^2) (l₁ : 2*x₁<D^2) (l₂ : 2*x₂<D^2) (l₃ : 2*x₃<D^2)
    (u₀ : D*x₁=A*x₀+a) (u₁ : D*x₂=A*x₁+b) (u₂ : D*x₃=A*x₂+c)
    (u₃ : D*x₄=A*x₃+d) (u₄ : D*x₅=A*x₄+e)
    (p : a=f ∨ a=g) (q : b=f ∨ b=g)
    (r : c=f ∨ c=g) (s : d=f ∨ d=g) (t : e=f ∨ e=g) :
    x₀=x₁ ∨ x₀=x₂ ∨ x₀=x₃ ∨ x₁=x₂ ∨ x₁=x₃ ∨ x₂=x₃ ∨ x₀=x₄ := by
  rcases binary p q r s t with h|h|h|h|h|h|h
  · have eq := same odd pos u₀ u₁ u₁ u₂ h.1 h.2 (by omega) (by omega)
    omega
  · have eq := same odd pos u₀ u₁ u₂ u₃ h.1 h.2 (by omega) (by omega)
    omega
  · have eq := same odd pos u₀ u₁ u₃ u₄ h.1 h.2 (by omega) (by omega)
    omega
  · have eq := same odd pos u₁ u₂ u₂ u₃ h.1 h.2 (by omega) (by omega)
    omega
  · have eq := same odd pos u₁ u₂ u₃ u₄ h.1 h.2 (by omega) (by omega)
    omega
  · have eq := same odd pos u₂ u₃ u₃ u₄ h.1 h.2 (by omega) (by omega)
    omega
  have eq := same odd pos (combine u₀ u₂) (combine u₁ u₃)
    (combine u₁ u₃) (combine u₂ u₄) h.1 h.2 (by omega) (by omega)
  omega

private theorem height (low : 2*(x+1)*27^n < 32^n) {i : Nat} (l : i≤3*n) :
    2*run x i < (2^n)^2 := by
  have rate : 2*(x+1)*3^(3*n) < 2^(3*n)*(2^n)^2 := by
    rw [← Nat.pow_mul, ← Nat.pow_add, show 3*n+n*2=5*n by omega,
      Nat.pow_mul, Nat.pow_mul]
    exact low
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le l
  rw [hj,Nat.pow_add,Nat.pow_add 2,Nat.mul_assoc (2^i) (2^j),Nat.mul_left_comm (2^i) (2^j)] at rate
  have h : 2*(x+1)*3^i < 2^i*(2^n)^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    apply Nat.lt_of_le_of_lt _ rate
    rw [Nat.mul_comm (2^j),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  apply Nat.lt_of_le_of_lt _ h
  rw [Nat.mul_left_comm (2^i), Nat.mul_comm (2*(x+1)), Nat.mul_left_comm (3^i)]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Factors.forward x i))

/-- The two allowed parity words need not be distinct. -/
def Tiled (x n : Nat) :=
  ∃ U V : List Bool, U.length=n ∧ V.length=n ∧ Family.count U=Family.count V ∧
    ∀ i : Nat, i<5 →
      Family.trace 1 (run x (i*n)) U (run x ((i+1)*n)) ∨
      Family.trace 1 (run x (i*n)) V (run x ((i+1)*n))

private theorem read {U V : List Bool} (lu : U.length=n) (lv : V.length=n)
    (weight : Family.count U=Family.count V)
    (h : Family.trace 1 x U y ∨ Family.trace 1 x V y) :
    ∃ c : Nat, 2^n*y=3^Family.count U*x+c ∧
      (c=Family.correction U ∨ c=Family.correction V) := by
  rcases h with l|r
  · have eq := Family.affine_trace (by decide : 1%2=1) U l
    rw [lu,Nat.one_mul] at eq
    exact ⟨_,eq,Or.inl rfl⟩
  have eq := Family.affine_trace (by decide : 1%2=1) V r
  rw [lv,Nat.one_mul,← weight] at eq
  exact ⟨_,eq,Or.inr rfl⟩

theorem collision (low : 2*(x+1)*27^n < 32^n) (tiles : Tiled x n) :
    ∃ i j : Nat, i<j ∧ j≤4 ∧ run x (i*n) = run x (j*n) := by
  obtain ⟨U,V,lu,lv,weight,path⟩ := tiles
  obtain ⟨_,u0,p0⟩ := read lu lv weight (path 0 (by decide))
  obtain ⟨_,u1,p1⟩ := read lu lv weight (path 1 (by decide))
  obtain ⟨_,u2,p2⟩ := read lu lv weight (path 2 (by decide))
  obtain ⟨_,u3,p3⟩ := read lu lv weight (path 3 (by decide))
  obtain ⟨_,u4,p4⟩ := read lu lv weight (path 4 (by decide))
  have h := repeat_of_two ((by decide : Nat.Coprime 2 3).pow n (Family.count U))
    (Nat.two_pow_pos n) (height low (i:=0*n) (by omega))
    (height low (i:=1*n) (by omega)) (height low (i:=2*n) (by omega))
    (height low (i:=3*n) (by omega)) u0 u1 u2 u3 u4 p0 p1 p2 p3 p4
  rcases h with r|r|r|r|r|r|r
  · exact ⟨0,1,by decide,by decide,r⟩
  · exact ⟨0,2,by decide,by decide,r⟩
  · exact ⟨0,3,by decide,by decide,r⟩
  · exact ⟨1,2,by decide,by decide,r⟩
  · exact ⟨1,3,by decide,by decide,r⟩
  · exact ⟨2,3,by decide,by decide,r⟩
  · exact ⟨0,4,by decide,by decide,r⟩

theorem obstruction (low : 2*(x+1)*27^n < 32^n) (tiles : Tiled x n) :
    ¬ Fresh x (4*n+1) := by
  intro fresh
  obtain ⟨i,j,lt,l,eq⟩ := collision low tiles
  have pos : 0<n := by
    by_cases h : n=0
    · rw [h,Nat.pow_zero] at low
      omega
    omega
  exact fresh _ _ (Nat.mul_lt_mul_of_pos_right lt pos)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_right n l)) eq

theorem escape (esc : Escapes x) (tiles : Tiled x n) :
    32^n ≤ 2*(x+1)*27^n := by
  apply Nat.le_of_not_gt
  intro low
  exact obstruction low tiles (fun i j l _ => esc i j l)

theorem cycle {t : Nat} (lap : Fresh x t) (tiles : Tiled x n)
    (low : 2*(x+1)*27^n < 32^n) : t ≤ 4*n := by
  apply Nat.le_of_not_gt
  intro lt
  exact obstruction low tiles (fun i j l u => lap i j l (by omega))


private theorem margin (k : Nat) :
    2^k*27^(5*k) ≤ 32^(5*k) := by
  rw [Nat.pow_mul 27, Nat.pow_mul 32, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) k

theorem scale {k : Nat} (small : x+1≤2^k) (large : 5*(k+2) ≤ n) :
    2*(x+1)*27^n < 32^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
  have bound : 2*(x+1)<2^(k+2) := by
    rw [Nat.pow_add]
    have := Nat.two_pow_pos k
    omega
  rw [Nat.pow_add 27, Nat.pow_add 32, ← Nat.mul_assoc]
  have lt := Nat.mul_lt_mul_of_pos_right bound
    (by exact Nat.pow_pos (by decide) : 0<27^(5*(k+2)))
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt
    (by exact Nat.pow_pos (by decide) : 0<27^j))
    (Nat.mul_le_mul (margin (k+2)) (Nat.pow_le_pow_left (by decide) j))

/-- The aligned block property supplied by equal-weight uniform substitutions. -/
theorem unbounded (patterns : ∀ k : Nat, ∃ n : Nat, k≤n ∧ Tiled x n) :
    ∃ i j : Nat, i<j ∧ run x i=run x j := by
  obtain ⟨n,l,t⟩ := patterns (5*(x+2))
  have low := scale (show x+1≤2^x from Nat.lt_two_pow_self) l
  obtain ⟨i,j,lt,b,eq⟩ := collision low t
  have pos : 0<n := by omega
  exact ⟨i*n,j*n,Nat.mul_lt_mul_of_pos_right lt pos,eq⟩

end Collatz.FiveBlocks
