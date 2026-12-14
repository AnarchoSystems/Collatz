import Collatz.Tracking
import Collatz.Branch

namespace Collatz.PowerSpacing
open Range

variable {n m M x y k R a i j r t D s T : Nat}

/-- Two-sided relative spacing for the powers needed at a split. -/
def Spacing (k D : Nat) :=
  0 < D ∧ ∀ i a, i < k → a ≤ i →
    (3^(a+1) < 2^(i+2) → 3^(a+1) ≤ D*(2^(i+2)-3^(a+1))) ∧
    (2^(i+2) < 3^(a+1) → 2^(i+2) ≤ D*(3^(a+1)-2^(i+2)))

/-- The window argument is local so this module works without the cycle
hypothesis in Range.squeeze or a dependency on another open PR. -/
private theorem squeeze (v : Band n m M x) (w : Band n m M y)
    (o : odds x k=a) (p : odds y k=a) (d : run x k%2≠run y k%2)
    (bx : m ≤ step (run x k) ∧ step (run x k) ≤ M)
    (byy : m ≤ step (run y k) ∧ step (run y k) ≤ M) :
    3*(3^a*(3*m)) ≤ 2^(k+1)*(2*M) ∧
    2^(k+1)*(2*m) ≤ 3^a*(M+2^(k+1)) := by
  have one {z : Nat} (b : Band n m M z) (u : odds z k=a)
      (l : run z k%2=1) (bound : step (run z k) ≤ M) :
      3*(3^a*(3*m)) ≤ 2^(k+1)*(2*M) := by
    have e := odd l
    apply Nat.le_trans (Nat.mul_le_mul_left 3 (sandwich b u).1)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have zero {z : Nat} (b : Band n m M z) (u : odds z k=a)
      (l : run z k%2=0) (bound : m ≤ step (run z k)) :
      2^(k+1)*(2*m) ≤ 3^a*(M+2^(k+1)) := by
    have e := even l
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (sandwich b u).2
  rcases Nat.mod_two_eq_zero_or_one (run x k) with l | l
  · exact ⟨one w p (by omega) byy.2,zero v o l bx.1⟩
  exact ⟨one v o l bx.2,zero w p (by omega) byy.1⟩

def Witness (k m R : Nat) :=
  ∃ i a : Nat, i < k ∧ a ≤ i ∧ 2^(i+1) ≤ R-1 ∧
    3*(3^a*(3*m)) ≤ 2^(i+1)*(2*(3*m+R)) ∧
    2^(i+1)*(2*m) ≤ 3^a*(3*m+R+2^(i+1))

private theorem band_bound (v : Band n m (3*m+R) x) (w : Band n m (3*m+R) y)
    (lo : 3*m+1 ≤ 2*x) (lt : x < y) (small : y < 2^k)
    (bx : ∀ i, i < k → m ≤ step (run x i) ∧ step (run x i) ≤ 3*m+R)
    (byy : ∀ i, i < k → m ≤ step (run y i) ∧ step (run y i) ≤ 3*m+R) :
    Witness k m R := by
  obtain ⟨i,e,o,d⟩ := split_at (Factors.distinct (Nat.lt_trans lt small) small (Nat.ne_of_lt lt))
  have gap := Nat.le_of_dvd (by omega : 0 < y-x) (Factors.divides (Nat.le_of_lt lt) e)
  have f := w.2.2
  have l : i < k := by
    apply Nat.lt_of_not_ge
    intro u
    have z := Nat.pow_le_pow_right (by decide : 0 < 2) u
    omega
  have u : 2^(i+1) ≤ R-1 := by rw [Nat.pow_succ']; omega
  obtain ⟨a1,a2⟩ := squeeze v w rfl o.symm d (bx i l) (byy i l)
  exact ⟨i,odds x i,l,odds_le x i,u,a1,a2⟩

private theorem after (n i : Nat) : run n (i+1) = step (run n i) :=
  run_add n i 1

private theorem witness (pos : 0 < m) (bits : 4*m ≤ 2^k) (fresh : Fresh n (2*k+3))
    (inside : ∀ i, i ≤ 3*k+2 → m ≤ run n i ∧ run n i ≤ 3*m+R)
    (wide : R ≤ m) : Witness k m R := by
  obtain ⟨s,t,lt,hi,bad⟩ := separation k (run n)
    (fun i j a u => fresh i j a (by omega)) (by
      intro i j a b
      have l := inside i (by omega)
      have h := inside j (by omega)
      omega)
  have pair : ∃ i j, i ≤ 2*k+1 ∧ j ≤ 2*k+1 ∧ 3*run n i < run n j := by
    apply Classical.byContradiction
    intro no
    apply bad
    intro u l
    rw [← run_add,← run_add]
    exact ⟨Nat.le_of_not_gt (fun z => no ⟨t+u,s+u,by omega,by omega,z⟩),
      Nat.le_of_not_gt (fun z => no ⟨s+u,t+u,by omega,by omega,z⟩)⟩
  obtain ⟨i,j,li,lj,rise⟩ := pair
  have low := inside i (by omega)
  have high := inside j (by omega)
  have a := inside (i+1) (by omega)
  have b := inside (j+1) (by omega)
  have l : 2*run n (i+1) = 3*run n i+1 := by
    rw [after] at a
    rw [after]
    rcases Nat.mod_two_eq_zero_or_one (run n i) with e | e
    · have h := even e
      omega
    exact odd e
  have h : 2*run n (j+1) = run n j := by
    rw [after] at b
    rw [after]
    rcases Nat.mod_two_eq_zero_or_one (run n j) with e | e
    · exact even e
    have z := odd e
    omega
  have ne : run n (i+1) ≠ run n (j+1) := by
    rcases Nat.lt_trichotomy i j with u | u | u
    · exact fresh _ _ (by omega) (by omega)
    · rw [u] at rise
      omega
    exact Ne.symm (fresh _ _ (by omega) (by omega))
  have future (p : Nat) (u : p ≤ 2*k+1) (q : Nat) (z : q < k) :
      m ≤ step (run (run n (p+1)) q) ∧ step (run (run n (p+1)) q) ≤ 3*m+R := by
    rw [← run_add,← after]
    exact inside _ (by omega)
  exact band_bound (x:=run n (i+1)) (y:=run n (j+1)) (n:=n) (k:=k)
    ⟨⟨_,rfl⟩,by omega,by omega⟩ ⟨⟨_,rfl⟩,by omega,by omega⟩
    (by omega) (by omega) (by omega) (future i li) (future j lj)


private theorem small_gap {A N : Nat} (u : N ≤ R) (lo : 3*(A*(3*m)) ≤ N*(2*(3*m+R)))
    (hi : N*(2*m) ≤ A*(3*m+R+N)) (ne : 3*A ≠ 2*N)
    (below : 3*A < 2*N → 3*A ≤ D*(2*N-3*A))
    (above : 2*N < 3*A → 2*N ≤ D*(3*A-2*N)) :
    m ≤ D*R := by
  rw [Nat.mul_left_comm A 3,Nat.mul_left_comm N 2,Nat.mul_add,Nat.mul_left_comm N 3] at lo
  rw [Nat.mul_left_comm N 2,Nat.mul_add,Nat.mul_add A,Nat.mul_left_comm A 3] at hi
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · have z := Nat.mul_le_mul_left A u
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*N-3*A by omega)
    have h := Nat.mul_le_mul_right R (below l)
    rw [Nat.mul_assoc 3,Nat.mul_comm D,Nat.mul_assoc] at h
    apply Nat.le_trans _ h
    rw [Nat.sub_mul,Nat.mul_assoc 2,Nat.mul_assoc 3]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*A-2*N by omega)
  have h := Nat.mul_le_mul_right R (above l)
  rw [Nat.mul_assoc 2,Nat.mul_comm D,Nat.mul_assoc] at h
  apply Nat.le_trans _ h
  rw [Nat.sub_mul,Nat.mul_assoc 2,Nat.mul_assoc 3]
  omega

theorem gain (sp : Spacing k D) (data : Witness k m R) : m ≤ D*R := by
  obtain ⟨i,a,l,b,u,h,g⟩ := data
  obtain ⟨low,high⟩ := sp.2 i a l b
  apply small_gap (by omega) h g
  · rw [← Nat.pow_succ',← Nat.pow_succ']
    exact Ne.symm (Windows.distinct _ _ (Nat.succ_pos _))
  · rw [← Nat.pow_succ',← Nat.pow_succ']
    exact low
  rw [← Nat.pow_succ',← Nat.pow_succ']
  exact high

theorem surplus (sp : Spacing k D) (pos : 0 < m) (bits : 4*m ≤ 2^k)
    (fresh : Fresh n (2*k+3))
    (inside : ∀ i, i ≤ 3*k+2 → m ≤ run n i ∧ run n i ≤ 3*m+R) :
    m ≤ D*R := by
  by_cases wide : R ≤ m
  · exact gain sp (witness pos bits fresh inside wide)
  exact Nat.le_trans (by omega : m ≤ R) (Nat.le_mul_of_pos_left _ sp.1)

def NoDrop (n T : Nat) :=
  ∀ i j, i ≤ j → j ≤ T → run n i ≤ 3*run n j

private theorem advance (sp : Spacing k D) (esc : Fresh n (T+1)) (drops : NoDrop n T)
    (pos : 0 < m) (bits : 4*m ≤ 2^k)
    (floor : ∀ i, s ≤ i → i ≤ T → m ≤ run n i)
    (late : s+(3*k+2) ≤ i) (endTime : i ≤ T) :
    m ≤ D*(3*run n i-3*m) := by
  have b := floor i (by omega) endTime
  apply surplus sp pos bits (n:=run n s)
  · intro a b l u
    rw [← run_add,← run_add]
    exact esc _ _ (by omega) (by omega)
  intro j u
  rw [← run_add]
  have z := drops (s+j) i (by omega) endTime
  exact ⟨floor _ (by omega) (by omega),by omega⟩


/-- A fixed spacing parameter doubles every floor within 3D blocks. -/
theorem doubling (sp : Spacing k D) (esc : Fresh n (T+1)) (drops : NoDrop n T)
    (pos : 0 < m) (bits : 8*m ≤ 2^k)
    (floor : ∀ i, s ≤ i → i ≤ T → m ≤ run n i)
    (late : s+3*D*(3*k+2) ≤ i) (endTime : i ≤ T) :
    2*m ≤ run n i := by
  let u := (m-1)/(3*D)
  have pd := sp.1
  have sm : 3*D*u < m := by
    have e := Nat.mod_add_div (m-1) (3*D)
    unfold u
    omega
  have lg : m ≤ 3*D*(u+1) := by
    have e := Nat.mod_add_div (m-1) (3*D)
    have l := Nat.mod_lt (m-1) (show 0 < 3*D by omega)
    rw [Nat.mul_succ]
    unfold u
    omega
  have aux (q j : Nat) (a : s+q*(3*k+2) ≤ j) (b : j ≤ T) :
      2*m ≤ run n j ∨ m+q*(u+1) ≤ run n j := by
    induction q generalizing j with
    | zero =>
      rw [Nat.zero_mul,Nat.add_zero]
      exact Or.inr (floor _ (by omega) b)
    | succ q ih =>
      rw [Nat.succ_mul] at a
      by_cases done : 2*m ≤ m+q*(u+1)
      · have z := ih j (by omega) b
        exact Or.inl (by omega)
      have fl (l : Nat) (h : s+q*(3*k+2) ≤ l) (v : l ≤ T) :
          m+q*(u+1) ≤ run n l := by
        have z := ih l h v
        omega
      have z := advance sp esc drops (by omega : 0 < m+q*(u+1)) (by omega) fl
        (by omega : s+q*(3*k+2)+(3*k+2) ≤ j) b
      apply Or.inr
      rw [Nat.succ_mul q]
      apply Nat.le_of_not_gt
      intro bad
      have c := Nat.mul_le_mul_left D
        (by omega : 3*run n j-3*(m+q*(u+1)) ≤ 3*u)
      rw [Nat.mul_left_comm D 3,← Nat.mul_assoc] at c
      omega
  have z := aux (3*D) i late endTime
  omega

theorem growth (sp : Spacing k D) (esc : Fresh n (T+1)) (drops : NoDrop n T)
    (pos : 0 < n) (bits : 4*2^r ≤ 2^k)
    (late : r*(3*D*(3*k+2)) ≤ i) (endTime : i ≤ T) :
    2^r ≤ run n i := by
  induction r generalizing i with
  | zero =>
    rw [Nat.pow_zero]
    exact run_pos n i pos
  | succ r ih =>
    rw [Nat.pow_succ'] at bits
    rw [Nat.pow_succ']
    rw [Nat.succ_mul] at late
    apply doubling sp esc drops (Nat.two_pow_pos r) (by omega) _ late endTime
    intro j h v
    exact ih (by omega) h v

theorem drop_or_height (sp : Spacing k D) (esc : Fresh n (T+1)) (pos : 0 < n)
    (bits : 4*2^r ≤ 2^k) (late : r*(3*D*(3*k+2)) ≤ T) :
    (∃ i j, i ≤ j ∧ j ≤ T ∧ 3*run n j < run n i) ∨ 2^r ≤ run n T := by
  by_cases h : NoDrop n T
  · exact Or.inr (growth sp esc h pos bits late (Nat.le_refl T))
  apply Or.inl
  apply Classical.byContradiction
  intro no
  apply h
  intro i j l u
  exact Nat.le_of_not_gt (fun z => no ⟨i,j,l,u,z⟩)

/-- Use the checked gap table from Collatz.Branch. -/
theorem finite : Spacing 63 78 := by
  refine ⟨by decide,?_⟩
  intro i a l h
  have g : 20145*2^(i+2) < 19889*3^(a+1) ∨
      20145000*3^(a+1) < 19869111*2^(i+2) :=
    Range.gaps ⟨i+2,by omega⟩ ⟨a+1,by omega⟩ (Nat.succ_pos (i+1))
  omega

theorem concrete (pos : 0 < n) (esc : Fresh n (T+1)) (late : 2726334 ≤ T) :
    (∃ i j, i ≤ j ∧ j ≤ T ∧ 3*run n j < run n i) ∨ 2^61 ≤ run n T := by
  exact drop_or_height finite esc pos (by decide) late

end Collatz.PowerSpacing
