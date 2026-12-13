import Collatz.Mirror
import Collatz.Invariants
import Collatz.Factors

namespace Collatz.Range

def On (n x : Nat) := ∃ i, run n i=x

theorem next {n x : Nat} (h : On n x) : On n (step x) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+1,run_add n i 1⟩

structure Lap (n m M : Nat) : Prop where
  pos : 0<m
  low : On n m
  high : On n M
  bounds : ∀ {x}, On n x → m≤x ∧ x≤M
  prev : ∀ {x}, On n x → ∃ y, On n y ∧ step y=x

theorem extrema (n k : Nat) :
    ∃ m M, On n m ∧ On n M ∧ ∀ i≤k, m≤run n i ∧ run n i≤M := by
  induction k with
  | zero => exact ⟨n,n,⟨0,rfl⟩,⟨0,rfl⟩,by simp [run]⟩
  | succ k ih =>
    obtain ⟨m,M,l,h,b⟩ := ih
    let x := run n (k+1)
    have hx : On n x := ⟨k+1,rfl⟩
    refine ⟨min m x,max M x,?_,?_,fun i u => ?_⟩
    · rcases Nat.le_total m x with a|a
      · rwa [Nat.min_eq_left a]
      rwa [Nat.min_eq_right a]
    · rcases Nat.le_total M x with a|a
      · rwa [Nat.max_eq_right a]
      rwa [Nat.max_eq_left a]
    rcases Nat.eq_or_lt_of_le u with rfl|a
    · unfold x; omega
    have := b i (by omega)
    omega

theorem lap {n t : Nat} (pn : 0<n) (pt : 0<t) (cyc : run n t=n) :
    ∃ m M, Lap n m M := by
  obtain ⟨m,M,l,h,b⟩ := extrema n t
  refine ⟨m,M,?_,l,h,?_,?_⟩
  · obtain ⟨i,rfl⟩ := l; exact run_pos n i pn
  · rintro _ ⟨i,rfl⟩
    rw [← Nat.div_add_mod i t,run_add,run_cycle _ _ _ cyc]
    exact b _ (Nat.le_of_lt (Nat.mod_lt i pt))
  rintro _ ⟨i,rfl⟩
  refine ⟨run n (t+i-1),⟨_,rfl⟩,?_⟩
  change run (run n (t+i-1)) 1 = _
  rw [← run_add,show t+i-1+1=t+i by omega,run_add,cyc]

variable {n m M x y : Nat}

theorem even {z : Nat} (p : z%2=0) : 2*step z=z := by
  unfold step; rw [p]; simp; omega

theorem odd {z : Nat} (p : z%2=1) : 2*step z=3*z+1 := by
  unfold step; rw [p]; simp; omega

theorem ends (c : Lap n m M) : m%2=1 ∧ M%2=0 := by
  have := c.bounds (next c.low)
  have := c.bounds (next c.high)
  have := c.pos
  unfold step at *
  split at * <;> split at * <;> omega

def Adj (n x y : Nat) := On n x ∧ On n y ∧ x<y ∧ ∀ z, On n z → z≤x ∨ y≤z

theorem start (c : Lap n m M) (small : M≤3*m) : Adj n (step M) (step m) := by
  obtain ⟨o,e⟩ := ends c
  have := odd o
  have := even e
  refine ⟨next c.high,next c.low,by omega,fun z hz => ?_⟩
  obtain ⟨v,hv,rfl⟩ := c.prev hz
  have := c.bounds hv
  rcases Nat.mod_two_eq_zero_or_one v with a|a
  · have := even a; omega
  have := odd a; omega

theorem push (c : Lap n m M) (small : M≤3*m) (a : Adj n x y) (p : x%2=y%2) :
    Adj n (step x) (step y) ∧ 2*(step y-step x)=3^(x%2)*(y-x) := by
  obtain ⟨l,r,u,f⟩ := a
  have b := c.bounds l
  have d := c.bounds r
  have inc : step x<step y := by unfold step; split <;> split <;> omega
  refine ⟨⟨next l,next r,inc,fun z hz => ?_⟩,?_⟩
  · obtain ⟨v,hv,rfl⟩ := c.prev hz
    have := c.bounds hv
    have := f v hv
    unfold step; split <;> split <;> split <;> omega
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · have := even e; have := even (p.symm.trans e); rw [e]; omega
  have := odd e; have := odd (p.symm.trans e); rw [e]; omega

theorem boundary (c : Lap n m M) (small : M≤3*m) (a : Adj n x y) (p : x%2≠y%2) :
    x%2=1 ∧ y%2=0 ∧ step x=M ∧ step y=m := by
  obtain ⟨l,r,u,f⟩ := a
  have b := c.bounds (next l)
  have d := c.bounds (next r)
  have px : x%2=1 := by unfold step at b d; split at b <;> split at d <;> omega
  have py : y%2=0 := by omega
  have ex := odd px
  have ey := even py
  refine ⟨px,py,?_,?_⟩
  · obtain ⟨z,hz,g⟩ := c.prev c.high
    have := c.bounds hz
    have := f z hz
    have := c.pos
    unfold step at g; split at g <;> omega
  obtain ⟨z,hz,g⟩ := c.prev c.low
  have := c.bounds hz
  have := f z hz
  have := c.pos
  unfold step at g; split at g <;> omega

theorem follow (c : Lap n m M) (small : M≤3*m) (a : Adj n x y) {k : Nat}
    (diff : Factors.block x k ≠ Factors.block y k) :
    ∃ i j u v, u=run x i ∧ v=run y i ∧ u<v ∧ u%2=1 ∧ v%2=0 ∧ step u=M ∧ step v=m ∧
      2^i*(v-u)=3^j*(y-x) := by
  induction k generalizing x y with
  | zero => exact False.elim (diff rfl)
  | succ k ih =>
    by_cases p : x%2=y%2
    · obtain ⟨a',e⟩ := push c small a p
      obtain ⟨i,j,u,v,ux,vy,l,o,b,s,t,f⟩ := ih a' (fun g => diff (by rw [Factors.block,Factors.block,p,g]))
      refine ⟨i+1,j+x%2,u,v,ux,vy,l,o,b,s,t,?_⟩
      rw [Nat.pow_succ',Nat.mul_assoc,f,Nat.mul_left_comm, e,Nat.pow_add,Nat.mul_assoc]
    obtain ⟨o,b,s,t⟩ := boundary c small a p
    exact ⟨0,0,x,y,rfl,rfl,a.2.2.1,o,b,s,t,by simp⟩

theorem unit {i j d : Nat} (e : 2^(i+2)*d=3^j*(3*d+1)) : i=0 ∧ j=0 ∧ d=1 := by
  have cop : (3^j).Coprime (2^(i+2)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  obtain ⟨z,rfl⟩ := cop.dvd_of_dvd_mul_left (show 3^j ∣ 2^(i+2)*d from ⟨_,e⟩)
  rw [Nat.mul_left_comm,← Nat.mul_assoc 3,← Nat.pow_succ'] at e
  have f := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) e
  change 2^(i+2)*z=3^(j+1)*z+1 at f
  have l : 3^(j+1)<2^(i+2) := Nat.lt_of_mul_lt_mul_right
    (by omega : 3^(j+1)*z<2^(i+2)*z)
  obtain ⟨D,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  rw [g,Nat.add_mul] at f
  have r : D*z=1 := by omega
  have hd := Nat.eq_one_of_dvd_one (show D ∣ 1 from ⟨z,r.symm⟩)
  subst D; simp at r; subst z
  obtain ⟨s,t⟩ := Invariants.unit_denominator (Nat.succ_pos _) g
  rw [show j=0 by omega]
  exact ⟨by omega,rfl,rfl⟩

/-- A positive ordinary cycle contained in [m,3m] is the trivial lap. -/
theorem narrow (c : Lap n m M) (small : M≤3*m) : m=1 ∧ M=2 := by
  have a := start c small
  have f := c.bounds a.1
  have g := c.bounds a.2.1
  have k : M<2^M := Nat.lt_two_pow_self
  have diff := Factors.distinct (Nat.lt_of_le_of_lt f.2 k)
    (Nat.lt_of_le_of_lt g.2 k) (Nat.ne_of_lt a.2.2.1)
  obtain ⟨i,j,u,v,ux,vy,l,o,b,s,t,h⟩ := follow c small a diff
  obtain ⟨om,eM⟩ := ends c
  have := even eM
  have := odd om
  have := even b
  have := odd o
  have := a.2.2.1
  have q : 4*(step m-step M)=3*(v-u)+1 := by omega
  have w : 2^(i+2)*(v-u)=3^j*(3*(v-u)+1) := by
    rw [Nat.pow_add,Nat.mul_comm (2^i),Nat.mul_assoc,h,← q,Nat.mul_left_comm]
  obtain ⟨rfl,_,one⟩ := unit w
  -- With no common steps, the two states at the cut are the first images.
  simp only [run] at ux vy
  omega

theorem wide (c : Lap n m M) (big : 2<n) : 3*m+5 ≤ M := by
  have above : 3*m<M := by
    apply Nat.lt_of_not_ge
    intro small
    have := (narrow c small).2
    have := c.bounds (x:=n) ⟨0,rfl⟩
    omega
  obtain ⟨v,hv,s⟩ := c.prev c.high
  have := c.bounds hv
  obtain ⟨l,r⟩ := ends c
  unfold step at s
  split at s <;> omega

theorem cycle_range {n t : Nat} (big : 2<n) (pt : 0<t) (cyc : run n t=n) :
    ∃ m M, Lap n m M ∧ 3*m+5≤M := by
  obtain ⟨m,M,c⟩ := lap (by omega) pt cyc
  exact ⟨m,M,c,wide c big⟩

theorem mirror_test (t : Nat) : 5 ≤ Mirror.run 5 t ∧ Mirror.run 5 t ≤ 3*5 := by
  have := Mirror.orbit_5 t
  omega

end Collatz.Range
