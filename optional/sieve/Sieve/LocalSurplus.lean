import Collatz.Tracking
import Collatz.Band

namespace Collatz.LocalSurplus
open Range

variable {n m M x y k R a i j r t : Nat}

private theorem split (diff : Factors.block x k ≠ Factors.block y k) :
    ∃ i, i < k ∧ Factors.block x i = Factors.block y i ∧ odds x i = odds y i ∧
      run x i%2 ≠ run y i%2 := by
  induction k generalizing x y with
  | zero => exact False.elim (diff rfl)
  | succ k ih =>
    by_cases c : x%2 = y%2
    · obtain ⟨i,l,h,o,e⟩ := ih (x:=step x) (y:=step y)
        (fun z => diff (by rw [Factors.block,Factors.block,c,z]))
      exact ⟨i+1,by omega,by rw [Factors.block,Factors.block,c,h],by rw [odds,odds,c,o],e⟩
    exact ⟨0,by omega,rfl,rfl,c⟩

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

/-- Arithmetic from the private size lemma in Collatz.Band. -/
private theorem size {N A R : Nat} (le : N≤R)
    (lo : 3*(A*(3*m))≤N*(2*(3*m+R))) (hi : N*(2*m)≤A*(3*m+R+N))
    (sep : 3*A≠2*N) (unit : 2*N=3*A+1 → N=2) : m≤N*R := by
  rw [Nat.mul_left_comm A 3,Nat.mul_left_comm N 2,Nat.mul_add] at lo
  rw [Nat.mul_left_comm N 3] at lo
  rw [Nat.mul_left_comm N 2,Nat.mul_add,Nat.mul_add A,Nat.mul_left_comm A 3] at hi
  rcases Nat.lt_or_gt_of_ne sep with h|h
  · have u := Nat.mul_le_mul_left A le
    by_cases one : 2*N=3*A+1
    · have z := unit one
      have u1 : A=1 := by omega
      rw [u1] at hi
      rw [show N=2 by omega] at hi
      rw [show N=2 by omega]
      omega
    have d := Nat.mul_le_mul_right m (by omega : 3*A+2≤2*N)
    rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2] at d
    have z := Nat.mul_le_mul_right R (by omega : A≤N)
    omega
  have d := Nat.mul_le_mul_right m (show 2*N+1≤3*A from h)
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 2,Nat.one_mul] at d
  omega

/-- Integer data from the first split in a narrow interval. -/
def Witness (k m R : Nat) :=
  ∃ i a : Nat, i < k ∧ a ≤ i ∧ 2^(i+1) ≤ R-1 ∧
    3*(3^a*(3*m)) ≤ 2^(i+1)*(2*(3*m+R)) ∧
    2^(i+1)*(2*m) ≤ 3^a*(3*m+R+2^(i+1))

private theorem band_bound (v : Band n m (3*m+R) x) (w : Band n m (3*m+R) y)
    (lo : 3*m+1 ≤ 2*x) (lt : x < y) (small : y < 2^k)
    (bx : ∀ i, i < k → m ≤ step (run x i) ∧ step (run x i) ≤ 3*m+R)
    (byy : ∀ i, i < k → m ≤ step (run y i) ∧ step (run y i) ≤ 3*m+R) :
    Witness k m R := by
  obtain ⟨i,l,e,o,d⟩ := split (Factors.distinct (Nat.lt_trans lt small) small (Nat.ne_of_lt lt))
  have gap := Nat.le_of_dvd (by omega : 0 < y-x) (Factors.divides (Nat.le_of_lt lt) e)
  have f := w.2.2
  have u : 2^(i+1) ≤ R-1 := by rw [Nat.pow_succ']; omega
  obtain ⟨a1,a2⟩ := squeeze v w rfl o.symm d (bx i l) (byy i l)
  exact ⟨i,odds x i,l,odds_le x i,u,a1,a2⟩

private theorem after (n i : Nat) : run n (i+1) = step (run n i) :=
  run_add n i 1

theorem witness (pos : 0 < m) (bits : 4*m ≤ 2^k) (fresh : Fresh n (2*k+3))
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

/-- Only the first 2k+3 states need to be distinct. -/
theorem square (pos : 0 < m) (bits : 4*m ≤ 2^k) (fresh : Fresh n (2*k+3))
    (inside : ∀ i, i ≤ 3*k+2 → m ≤ run n i ∧ run n i ≤ 3*m+R) :
    m ≤ R*(R-1) := by
  by_cases wide : m < R
  · have z := Nat.mul_le_mul_left R (by omega : 1 ≤ R-1)
    omega
  obtain ⟨i,a,_,_,u,a1,a2⟩ := witness pos bits fresh inside (by omega)
  rw [Nat.mul_comm R]
  apply Nat.le_trans _ (Nat.mul_le_mul_right R u)
  apply size (by omega) a1 a2
  · rw [← Nat.pow_succ',← Nat.pow_succ']
    exact Ne.symm (Windows.distinct _ _ (Nat.succ_pos _))
  intro h
  rw [← Nat.pow_succ',← Nat.pow_succ'] at h
  have z := (Invariants.unit_denominator (Nat.succ_pos _) h).1
  rw [show i=0 by omega]

/-- The factor-three restriction applies to all ordered pairs. -/
def Drops (n : Nat) := ∀ i j, i ≤ j → run n i ≤ 3*run n j

theorem advance (esc : Escapes n) (drops : Drops n) (pj : 0 < j)
    (floor : ∀ i, t ≤ i → m ≤ run n i) (sq : j^2 ≤ m)
    (bits : 4*m ≤ 2^k) (late : t+(3*k+2) ≤ i) :
    3*m+j+1 ≤ 3*run n i := by
  apply Nat.le_of_not_gt
  intro small
  have pm : 0 < m := Nat.lt_of_lt_of_le (Nat.pow_pos pj) sq
  have fresh : Fresh (run n t) (2*k+3) := by
    intro a b l _
    rw [← run_add,← run_add]
    exact esc _ _ (by omega)
  have z : m ≤ j*(j-1) := by
    apply square pm bits fresh
    intro a l
    rw [← run_add]
    have h := drops (t+a) i (by omega)
    exact ⟨floor _ (by omega),by omega⟩
  have u := Nat.mul_lt_mul_of_pos_left (show j-1 < j by omega) pj
  rw [Nat.pow_two] at sq
  omega

private theorem stage (esc : Escapes n) (drops : Drops n) (pj : 0 < j)
    (floor : ∀ i, t ≤ i → j^2 ≤ run n i)
    (bits : 4*(j+1)^2 ≤ 2^k) (late : t+6*(3*k+2) ≤ i) :
    (j+1)^2 ≤ run n i := by
  have aux (q s : Nat) (l : t+q*(3*k+2) ≤ s) :
      (j+1)^2 ≤ run n s ∨ 3*j^2+q*(j+1) ≤ 3*run n s := by
    induction q generalizing s with
    | zero =>
      have z := floor s (by omega)
      rw [Nat.zero_mul]
      exact Or.inr (by omega)
    | succ q ih =>
      rw [Nat.succ_mul] at l
      let m := (3*j^2+q*(j+1)+2)/3
      by_cases h : (j+1)^2 ≤ m
      · rcases ih s (by omega) with z | z
        · exact Or.inl z
        unfold m at h
        exact Or.inl (by omega)
      have fl (a : Nat) (u : t+q*(3*k+2) ≤ a) : m ≤ run n a := by
        rcases ih a u with z | z
        · omega
        unfold m
        omega
      have sq : j^2 ≤ m := by
        unfold m
        omega
      have b : 4*m ≤ 2^k := by omega
      have z := advance esc drops pj fl sq b (by omega : t+q*(3*k+2)+(3*k+2) ≤ s)
      unfold m at z
      rw [Nat.succ_mul q]
      exact Or.inr (by omega)
  rcases aux 6 i late with z | z
  · exact z
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add j]
  rw [Nat.pow_two] at z
  omega

theorem growth (pos : 0 < n) (esc : Escapes n) (drops : Drops n)
    (bits : 4*(r+1)^2 ≤ 2^k) (late : 6*r*(3*k+2) ≤ i) :
    (r+1)^2 ≤ run n i := by
  induction r generalizing i with
  | zero =>
    have h := run_pos n i pos
    simp only [Nat.zero_add,Nat.one_pow]
    omega
  | succ r ih =>
    have b := Nat.pow_le_pow_left (show r+1 ≤ r+1+1 by omega) 2
    apply stage esc drops (Nat.succ_pos r) (t:=6*r*(3*k+2)) _ bits
    · rw [Nat.mul_succ 6,Nat.add_mul] at late
      exact late
    intro a h
    exact ih (by omega) h


/-- The suffix in the second alternative works for every target. -/
theorem dichotomy (pos : 0 < n) (esc : Escapes n) :
    (∀ s, ∃ i j, s ≤ i ∧ i ≤ j ∧ 3*run n j < run n i) ∨
    (∃ s, ∀ r k i, 4*(r+1)^2 ≤ 2^k → 6*r*(3*k+2) ≤ i →
      (r+1)^2 ≤ run n (s+i)) := by
  by_cases h : ∃ s, Drops (run n s)
  · obtain ⟨s,d⟩ := h
    have e : Escapes (run n s) := by
      intro a b l
      rw [← run_add,← run_add]
      exact esc _ _ (by omega)
    refine Or.inr ⟨s,?_⟩
    intro r k i bits late
    rw [run_add]
    exact growth (run_pos n s pos) e d bits late
  apply Or.inl
  intro s
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨s,?_⟩
  intro i j l
  rw [← run_add,← run_add]
  exact Nat.le_of_not_gt (fun z => no ⟨s+i,s+j,by omega,by omega,z⟩)

end Collatz.LocalSurplus
