import Collatz.Range
import Collatz.Dyadic

namespace Collatz.Range
variable {n m M x y : Nat}

theorem later (h : On n x) (t : Nat) : On n (run x t) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+t,run_add _ _ _⟩

theorem split_at {k : Nat} (diff : Factors.block x k ≠ Factors.block y k) :
    ∃ i, Factors.block x i=Factors.block y i ∧ odds x i=odds y i ∧
      run x i%2 ≠ run y i%2 := by
  induction k generalizing x y with
  | zero => exact False.elim (diff rfl)
  | succ k ih =>
    by_cases c : x%2=y%2
    · obtain ⟨i,h,o,e⟩ := ih (x:=step x) (y:=step y)
        (fun l => diff (by rw [Factors.block,Factors.block,c,l]))
      exact ⟨i+1,by rw [Factors.block,Factors.block,c,h],by rw [odds,odds,c,o],e⟩
    exact ⟨0,rfl,rfl,c⟩

def Band (n m M x : Nat) := On n x ∧ 3*m≤2*x ∧ 2*x≤M

theorem sandwich {k a : Nat} (v : Band n m M x) (o : odds x k=a) :
    3^a*(3*m) ≤ 2^(k+1)*run x k ∧
    2^(k+1)*run x k ≤ 3^a*(M+2^(k+1)) := by
  obtain ⟨l,u⟩ := Maximal.affine_error x k
  rw [o] at l u
  rw [Nat.pow_succ',Nat.mul_assoc]
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_left _ v.2.1)
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ l
  apply Nat.le_trans (Nat.mul_le_mul_left 2 u)
  rw [Nat.mul_add,Nat.mul_left_comm 2 (3^a),← Nat.mul_assoc 2 (2^k),Nat.mul_comm (2*2^k),
    ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right v.2.2 _)

/-- At the parity split the common multiplier must straddle the cut at 2m. -/
theorem squeeze (c : Lap n m M) {k a : Nat} (v : Band n m M x) (w : Band n m M y)
    (o : odds x k=a) (p : odds y k=a) (d : run x k%2≠run y k%2) :
    3*(3^a*(3*m)) ≤ 2^(k+1)*(2*M) ∧
    2^(k+1)*(2*m) ≤ 3^a*(M+2^(k+1)) := by
  have odd_bound {z : Nat} (b : Band n m M z) (u : odds z k=a) (l : run z k%2=1) :
      3*(3^a*(3*m)) ≤ 2^(k+1)*(2*M) := by
    have := c.bounds (next (later b.1 k))
    have := odd l
    apply Nat.le_trans (Nat.mul_le_mul_left 3 (sandwich b u).1)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have even_bound {z : Nat} (b : Band n m M z) (u : odds z k=a) (l : run z k%2=0) :
      2^(k+1)*(2*m) ≤ 3^a*(M+2^(k+1)) := by
    have := c.bounds (next (later b.1 k))
    have := even l
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (sandwich b u).2
  rcases Nat.mod_two_eq_zero_or_one (run x k) with l|l
  · exact ⟨odd_bound w p (by omega),even_bound v o l⟩
  exact ⟨odd_bound v o l,even_bound w p (by omega)⟩

private theorem size {N A R : Nat} (le : N≤R)
    (lo : 3*(A*(3*m))≤N*(2*(3*m+R))) (hi : N*(2*m)≤A*(3*m+R+N))
    (sep : 3*A≠2*N) (unit : 2*N=3*A+1 → N=2) : m≤N*R := by
  rw [Nat.mul_left_comm A 3,Nat.mul_left_comm N 2,Nat.mul_add] at lo
  rw [Nat.mul_left_comm N 3] at lo
  rw [Nat.mul_left_comm N 2,Nat.mul_add,Nat.mul_add A,Nat.mul_left_comm A 3] at hi
  rcases Nat.lt_or_gt_of_ne sep with h|h
  · have u := Nat.mul_le_mul_left A le
    by_cases one : 2*N=3*A+1
    · have := unit one
      have : A=1 := by omega
      subst A
      rw [show N=2 by omega] at hi ⊢
      omega
    have d := Nat.mul_le_mul_right m (by omega : 3*A+2≤2*N)
    rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2] at d
    have := Nat.mul_le_mul_right R (by omega : A≤N)
    omega
  have d := Nat.mul_le_mul_right m (show 2*N+1≤3*A from h)
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2,Nat.one_mul] at d
  omega

theorem band_power (c : Lap n m M) (big : 2<n) (v : Band n m M x)
    (w : Band n m M y) (l : x<y) :
    ∃ i, 2^i ∣ y-x ∧ m ≤ 2^(i+1)*(M-3*m) := by
  have hr := wide c big
  have k : M<2^M := Nat.lt_two_pow_self
  have diff := Factors.distinct (Nat.lt_of_le_of_lt (c.bounds v.1).2 k)
    (Nat.lt_of_le_of_lt (c.bounds w.1).2 k) (Nat.ne_of_lt l)
  obtain ⟨i,e,o,d⟩ := split_at diff
  have bound := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (Nat.le_of_lt l) e)
  have f := v.2.1
  have g := w.2.2
  obtain ⟨lo,hi⟩ := squeeze c v w rfl o.symm d
  have u : 2^(i+1)≤2*(y-x) := by rw [Nat.pow_succ']; omega
  refine ⟨i,Factors.divides (Nat.le_of_lt l) e,?_⟩
  apply size (A:=3^odds x i) (by omega)
  · rwa [Nat.add_sub_of_le (by omega : 3*m≤M)]
  · rwa [Nat.add_sub_of_le (by omega : 3*m≤M)]
  · rw [← Nat.pow_succ',← Nat.pow_succ']
    exact Ne.symm (Windows.distinct _ _ (Nat.succ_pos _))
  intro h
  rw [← Nat.pow_succ',← Nat.pow_succ'] at h
  have := (Invariants.unit_denominator (Nat.succ_pos _) h).1
  rw [show i=0 by omega]

theorem band_spacing (c : Lap n m M) (big : 2<n) (v : Band n m M x)
    (w : Band n m M y) (l : x<y) : m ≤ 2*(y-x)*(M-3*m) := by
  obtain ⟨i,d,h⟩ := band_power c big v w l
  rw [Nat.pow_succ'] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) d)))

theorem surplus (c : Lap n m M) (big : 2<n) :
    ∃ k, 0<k ∧ 2^k ∣ M-3*m-1 ∧ m ≤ 2^k*(M-3*m) := by
  have := wide c big
  obtain ⟨o,e⟩ := ends c
  have := even e
  have := odd o
  obtain ⟨i,d,h⟩ := band_power c big (x:=step m) (y:=step M)
    ⟨next c.low,by omega,by omega⟩ ⟨next c.high,by omega,by omega⟩ (by omega)
  refine ⟨i+1,Nat.succ_pos _,?_,h⟩
  rw [Nat.pow_succ',show M-3*m-1=2*(step M-step m) by omega]
  exact Nat.mul_dvd_mul_left _ d

theorem square (c : Lap n m M) (big : 2<n) :
    m ≤ (M-3*m-1)*(M-3*m) := by
  have := wide c big
  obtain ⟨k,_,d,h⟩ := surplus c big
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega) d))

end Collatz.Range
