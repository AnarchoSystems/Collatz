import Collatz.Pump

namespace Collatz.Polymaps.ExactBudget

variable {a e u v k n : Nat}

def total (x : Nat → Nat) (m : Nat) := ((List.range m).map x).sum

private theorem next (x : Nat → Nat) (m : Nat) :
    total x (m+1) = total x m + x m := by
  simp [total, List.range_succ]

/-- Binary divisibility at every threshold, including k = 0. -/
theorem link (odd : Nat.Coprime 2 a) (eq : 2^e*v = a*u) (k : Nat) :
    Iff (2^(e+k) ∣ u) (2^k ∣ v) := by
  rw [Nat.pow_add]
  refine Iff.intro ?_ ?_
  · intro d
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^e)
    rw [eq]
    exact Nat.dvd_mul_left_of_dvd d _
  · intro d
    rw [← Nat.pow_add]
    apply (odd.pow_left (e+k)).dvd_of_dvd_mul_left
    rw [← eq, Nat.pow_add]
    exact Nat.mul_dvd_mul_left _ d

/-- Only indices 0 through n are read. Consecutive links share the same payload. -/
def Run (x f : Nat → Nat) (n : Nat) :=
  0 < x 0 ∧ ∀ i, i < n → 0 < f i ∧
    ∃ a : Nat, Nat.Coprime 2 a ∧ 2^(f i)*x (i+1) = a*x i

variable {x f : Nat → Nat}

theorem chain (h : Run x f n) (k : Nat) :
    Iff (2^(total f n+k) ∣ x 0) (2^k ∣ x n) := by
  induction n generalizing k with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨_,a,odd,eq⟩ := h.2 n (by omega)
    have prev : Run x f n := ⟨h.1,fun i hi => h.2 i (by omega)⟩
    rw [next, Nat.add_assoc, ih prev, link odd eq]

private theorem length (h : Run x f n) : n ≤ total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev : Run x f n := ⟨h.1,fun i hi => h.2 i (by omega)⟩
    have r := ih prev
    have s := (h.2 n (by omega)).1
    rw [next]
    omega

theorem budget (h : Run x f n) :
    n ≤ total f n ∧ 2^(total f n) ∣ x 0 ∧ 2^(total f n) ≤ x 0 := by
  have d : 2^(total f n) ∣ x 0 := by
    simpa using (chain h 0).mpr (by simp)
  exact ⟨length h,d,Nat.le_of_dvd h.1 d⟩

theorem no_return (h : Run x f n) (pos : 0 < n) : x n ≠ x 0 := by
  intro eq
  have large := length h
  have all : ∀ k : Nat, 2^k ∣ x 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have d := (chain h k).mpr (by rw [eq]; exact ih)
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : k+1 ≤ total f n+k)) d
  exact Nat.not_lt_of_ge (Nat.le_of_dvd h.1 (all (x 0))) Nat.lt_two_pow_self

theorem bits {B : Nat} (h : Run x f n) (size : x 0 ≤ 2^B) :
    total f n ≤ B :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (budget h).2.2 size)

variable {X F : Nat → Nat → Nat} {l w B r : Nat → Nat}
variable {p q A C U R : Nat}

private theorem sum_bound
    (runs : ∀ j, j < n → Run (X j) (F j) (l j))
    (size : ∀ j, j < n → X j 0 ≤ 2^(B j))
    (cost : ∀ j, j < n →
      q*l j ≤ p*(A*w j+C*total (F j) (l j))+r j) :
    q*total l n ≤ p*(A*total w n+C*total B n)+total r n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih (fun i hi => runs i (by omega))
      (fun i hi => size i (by omega)) (fun i hi => cost i (by omega))
    have cap := bits (runs n (by omega)) (size n (by omega))
    have curr : q*l n ≤ p*(A*w n+C*B n)+r n :=
      Nat.le_trans (cost n (by omega)) (Nat.add_le_add_right
        (Nat.mul_le_mul_left p (Nat.add_le_add_left
          (Nat.mul_le_mul_left C cap) _)) _)
    rw [next, next, next, next]
    simp only [Nat.mul_add] at prev
    simp only [Nat.mul_add] at curr
    simp only [Nat.mul_add]
    omega

/-- A and C allow a rational relaxation of the recovery rate.
The extra recovery cost R and the individual run errors r remain visible. -/
theorem count
    (runs : ∀ j, j < n → Run (X j) (F j) (l j))
    (size : ∀ j, j < n → X j 0 ≤ 2^(B j))
    (cost : ∀ j, j < n →
      q*l j ≤ p*(A*w j+C*total (F j) (l j))+r j)
    (recovery : C*total B n ≤ A*U+R) :
    q*total l n ≤ p*(A*(total w n+U)+R)+total r n := by
  rw [Nat.mul_add A, Nat.add_assoc (A*total w n)]
  exact Nat.le_trans (sum_bound runs size cost)
    (Nat.add_le_add_right (Nat.mul_le_mul_left p
      (Nat.add_le_add_left recovery _)) _)

/-- The same positive payload v = 6t is reached from 8t by contraction
and from 4t by growth. The tags are 1, 5 and 1 respectively. -/
theorem controls (t : Nat) (pos : 0 < t) :
    2^2*(1+6*t) = 3*(1+8*t)+1 ∧
    2^2*(5+6*t) = 3*(5+8*t)+5 ∧
    2^1*(1+6*t)+1 = 3*(1+4*t) ∧
    4*t < 6*t ∧ 6*t < 8*t ∧
    (∀ k, Iff (2^(2+k) ∣ 8*t) (2^k ∣ 6*t)) ∧
    (∀ k, Iff (2^(1+k) ∣ 4*t) (2^k ∣ 6*t)) := by
  have odd : Nat.Coprime 2 3 := by decide
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · exact link odd (by omega)
  · exact link odd (by omega)

end Collatz.Polymaps.ExactBudget
