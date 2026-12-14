import Collatz.Normalized
import Collatz.Mirror

namespace Collatz.Polymaps.ShiftedGap
open Family

variable {x s u v d h p K B m T : Nat}

private theorem word (x h : Nat) :
    ∃ w : List Bool, w.length = h ∧ trace 1 x w (run x h) := by
  induction h generalizing x with
  | zero => exact ⟨List.nil,rfl,rfl⟩
  | succ h ih =>
    obtain ⟨w,l,z⟩ := ih (step x)
    by_cases b : x%2=0
    · exact ⟨List.cons false w,by simp [l],b,z⟩
    exact ⟨List.cons true w,by simp [l],show x%2=1 by omega,z⟩

private theorem bounds (w : List Bool) :
    3^count w ≤ 3^w.length ∧ Family.correction w ≤ 3^w.length := by
  induction w with
  | nil => simp [count, Family.correction]
  | cons a w ih =>
    have c := Nat.pow_le_pow_right (by decide : 0<3) (Bool.toNat_le a)
    have l := Nat.mul_le_mul_right (3^count w) c
    have r := Nat.mul_le_mul_right (3^count w) (Bool.toNat_le a)
    rw [List.length_cons,Nat.pow_succ,count,Family.correction,Nat.pow_add]
    omega

private theorem small {A C X Y : Nat} (e : A+X=C+Y) (l : A<d) (r : C<d)
    (dx : d ∣ X) (dy : d ∣ Y) : A=C := by
  have z := congrArg (fun t => t%d) e
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd dx, Nat.mod_eq_zero_of_dvd dy,
    Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r, Nat.add_zero] at z
  exact z

theorem ordinary (x n : Nat) : runB 1 x n = run x n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (step x)

theorem separation (path : run (s+u) h = s+v) (l : d ∣ u) (r : d ∣ v) :
    run s h = s ∨ d ≤ (s+1)*3^h := by
  obtain ⟨w,len,tr⟩ := word (s+u) h
  rw [path] at tr
  by_cases low : d ≤ (s+1)*3^h
  · exact Or.inr low
  have eq := affine_trace (by decide : 1%2=1) w tr
  rw [Nat.mul_add,Nat.mul_add (3^count w)] at eq
  have b := bounds w
  rw [← len] at low
  rw [Nat.succ_mul, Nat.mul_comm s] at low
  have left := Nat.mul_le_mul_right s (Nat.pow_le_pow_left (by decide : 2≤3) w.length)
  have right := Nat.mul_le_mul_right s b.1
  have z : 2^w.length*s = 3^count w*s+1*Family.correction w :=
    small (d:=d) (X:=2^w.length*v) (Y:=3^count w*u) (by omega)
      (by omega) (by omega) (Nat.dvd_mul_left_of_dvd r _) (Nat.dvd_mul_left_of_dvd l _)
  have tag := realize (by decide : 1%2=1) w s s z
  rw [← len, ← ordinary]
  exact Or.inl (returns w tag)

def Nonreturn (s : Nat) := ∀ n : Nat, 0 < n → run s n ≠ s

theorem gap (non : Nonreturn s) (base : 2 ≤ p) (size : s+1 ≤ 2^B)
    (pos : 0 < h) (path : run (s+u) h = s+v) (l : p^K ∣ u) (r : p^K ∣ v) :
    K ≤ B + 2*h := by
  have bound := (separation path l r).resolve_left (non h pos)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_add, Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left base K)
    (Nat.le_trans bound (Nat.mul_le_mul size (Nat.pow_le_pow_left (by decide) h)))

private theorem slots {a b d : Nat} (pd : 0 < d) (sep : a+d ≤ b) :
    a/d < b/d := by
  apply (Nat.le_div_iff_mul_le pd).mpr
  rw [Nat.succ_mul]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.div_mul_le_self a d) d) sep

/-- t gives the observation times and j the distinct register exponents. -/
theorem count_visits (non : Nonreturn s) (base : 2 ≤ p) (size : s+1 ≤ 2^B)
    (t j : Nat → Nat) (time : ∀ i, i<m → t i ≤ T)
    (hit : ∀ i, i<m → run x (t i) = s+p^(j i))
    (order : ∀ i k, i<k → k<m → t i < t k)
    (distinct : ∀ i k, i<k → k<m → j i ≠ j k) (K : Nat) :
    (m-K-1)*(K-B) ≤ 2*T := by
  by_cases low : K ≤ B
  · rw [Nat.sub_eq_zero_of_le low, Nat.mul_zero]
    omega
  have pd : 0 < K-B := by omega
  let code := fun i => ite (j i < K) (j i) (K + (2*t i)/(K-B))
  have unique : ((List.range m).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i k a b lt
    have hi := List.mem_range.mp a
    have hk := List.mem_range.mp b
    change code i ≠ code k
    unfold code
    by_cases c : j i < K
    · rw [ite_eq_left c]
      by_cases e : j k < K
      · rw [ite_eq_left e]
        exact distinct i k lt hk
      rw [ite_eq_right e]
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le c (Nat.le_add_right _ _))
    rw [ite_eq_right c]
    by_cases e : j k < K
    · rw [ite_eq_left e]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le e (Nat.le_add_right _ _))
    rw [ite_eq_right e]
    have ord := order i k lt hk
    have path : run (s+p^(j i)) (t k-t i) = s+p^(j k) := by
      rw [← hit i hi, ← run_add, Nat.add_sub_of_le (Nat.le_of_lt ord), hit k hk]
    have g := gap non base size (by omega : 0 < t k-t i) path
      (Nat.pow_dvd_pow p (by omega : K ≤ j i)) (Nat.pow_dvd_pow p (by omega : K ≤ j k))
    have z := slots (a:=2*t i) (b:=2*t k) pd (by omega)
    omega
  have sub : List.Subset ((List.range m).map code) (List.range (K+2*T/(K-B)+1)) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    apply List.mem_range.mpr
    have a := time i (List.mem_range.mp hi)
    have l : 2*t i/(K-B) ≤ 2*T/(K-B) := Nat.div_le_div_right (Nat.mul_le_mul_left 2 a)
    unfold code
    by_cases c : j i < K
    · rw [ite_eq_left c]
      exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    rw [ite_eq_right c]
    exact Nat.lt_succ_of_le (Nat.add_le_add_left l _)
  have bound := unique.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at bound
  apply (Nat.le_div_iff_mul_le pd).mp
  rw [Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add, Nat.add_comm _ K]
  exact Nat.le_trans bound (by rw [Nat.add_assoc]; exact Nat.le_refl _)

private theorem balance (n : Nat) :
    n^2 ≤ 4*((n-n/2)*(n/2))+1 := by
  have e := Nat.div_add_mod n 2
  have r := Nat.mod_lt n (by decide : 0 < 2)
  have aux : ∀ a : Nat, n/2 = a → n^2 ≤ 4*((n-a)*a)+1 := by
    intro a l
    by_cases b : n = a+a
    · rw [show n-a = a by omega, b, Nat.pow_two, Nat.add_mul, Nat.mul_add]
      omega
    rw [show n-a = a+1 by omega, show n = a+a+1 by omega, Nat.pow_two]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  exact aux _ rfl

theorem quadratic (non : Nonreturn s) (base : 2 ≤ p) (size : s+1 ≤ 2^B)
    (t j : Nat → Nat) (time : ∀ i, i<m → t i ≤ T)
    (hit : ∀ i, i<m → run x (t i) = s+p^(j i))
    (order : ∀ i k, i<k → k<m → t i < t k)
    (distinct : ∀ i k, i<k → k<m → j i ≠ j k) :
    (m-B-1)^2 ≤ 8*T+1 := by
  let n := m-B-1
  have c := count_visits non base size t j time hit order distinct (B+n/2)
  rw [show m-(B+n/2)-1 = n-n/2 by unfold n; omega,
    show B+n/2-B = n/2 by omega] at c
  have l := balance n
  change n^2 ≤ _
  omega

theorem reaches_one (large : 2 < s) (hit : run s h = 1) : Nonreturn s := by
  intro n pos eq
  exact Nat.not_lt_of_ge (cycle_trivial s n h pos eq hit) large

theorem five : Nonreturn 5 :=
  reaches_one (h:=4) (by decide) (by decide)

theorem mirror (n : Nat) : Mirror.run (5+2^3*n) 3 = 5+9*n := by
  rw [Mirror.affine, Mirror.cycle_5]
  rfl

theorem plus (n : Nat) : runB 5 (5+2^2*n) 2 = 5+3*n := by
  have a : stepB 5 (5+2^2*n) = 10+6*n := by
    unfold stepB
    rw [ite_eq_right (by omega : ¬ (5+2^2*n)%2=0)]
    omega
  change stepB 5 (stepB 5 (5+2^2*n)) = _
  rw [a]
  unfold stepB
  rw [ite_eq_left (by omega : (10+6*n)%2=0)]
  omega

theorem controls (K : Nat) :
    Nonreturn 5 ∧ Mirror.run 5 3 = 5 ∧ runB 5 5 2 = 5 ∧
    Mirror.run (5+2^3*2^K) 3 = 5+9*2^K ∧ runB 5 (5+2^2*2^K) 2 = 5+3*2^K :=
  ⟨five,Mirror.cycle_5,by decide,mirror _,plus _⟩

end Collatz.Polymaps.ShiftedGap
