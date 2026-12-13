import Collatz.Moving
import Collatz.ABC

namespace Collatz.Waves

open Moving

/-- At time i an even input precedes a wave minimum at i+1. -/
def Starts (n i : Nat) :=
  (run n i)%2 = 0 ∧ (run n (i+1))%2 = 1 ∧ (run n (i+2))%2 = 1

private theorem even_later (n : Nat) : ∃ i, run n i % 2 = 0 := by
  apply Classical.byContradiction
  intro no
  have div (k x : Nat) (all : ∀ i, run x i % 2 ≠ 0) : 2^k ∣ x+1 := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have odd : x%2 ≠ 0 := all 0
      have h := ih (step x) (fun i => all (i+1))
      have e : (step x+1)*2 = 3*(x+1) := by unfold step; split <;> omega
      have u := Nat.mul_dvd_mul h (Nat.dvd_refl 2)
      rw [e, ← Nat.pow_succ] at u
      exact ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left u
  have h := Nat.le_of_dvd (Nat.succ_pos n) (div (n+1) n (fun i h => no ⟨i,h⟩))
  exact Nat.not_lt_of_ge h (Nat.lt_two_pow_self)

private theorem from_even (x : Nat) (esc : Escapes x) (ev : x%2=0) :
    ∃ i, Starts x i := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have high : 8 ≤ x := esc.high 0
    have e : step x = x/2 := by simp [step,ev]
    by_cases h : step x%2=0
    · obtain ⟨i,a⟩ := ih (step x) (by omega) (esc.tail 1) h
      exact ⟨i+1,a⟩
    by_cases g : step (step x)%2=0
    · have lt : step (step x)<x := by rw [step,ite_eq_right h]; omega
      obtain ⟨i,a⟩ := ih _ lt (esc.tail 2) g
      exact ⟨i+2,a⟩
    exact ⟨0,ev,show step x%2=1 by omega,show step (step x)%2=1 by omega⟩

theorem cofinal {n : Nat} (esc : Escapes n) (N : Nat) :
    ∃ i ≥ N, Starts n i := by
  obtain ⟨j,h⟩ := even_later (run n N)
  rw [← run_add] at h
  obtain ⟨i,a⟩ := from_even _ (esc.tail _) h
  refine ⟨N+j+i,by omega,?_⟩
  simpa only [Starts, Nat.add_assoc, run_add] using a

/-- Only the first two entries of the generated support are needed. -/
theorem first_pair {q B x R : Nat} (abc : Diophantine.ABC q B)
    (odd : x%2=1) (pos : 0<R) (a : Supported (x+1) R) (b : Supported (step x) R) :
    (step x+1)^q ≤ B*(3*R)^(q+1) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  have eq : step x+1 = 3*((x+1)/2) := by unfold step; split <;> omega
  have d : (x+1)/2 ∣ R^i := Nat.dvd_trans ⟨2,by omega⟩ hi
  refine abc (step x) 1 (3*R) (j+i+1) (by unfold step; split <;> omega)
    (by decide) (by omega) (by simp) ?_
  rw [Nat.mul_one,eq,Nat.mul_left_comm, Nat.mul_pow]
  apply Nat.mul_dvd_mul
  · exact Nat.pow_dvd_pow 3 (show 1 ≤ j+i+1 by omega)
  · exact Nat.dvd_trans (Nat.mul_dvd_mul hj d)
      (by rw [← Nat.pow_add]; exact Nat.pow_dvd_pow _ (by omega))

/-- Every sufficiently late wave escapes any fixed finite prime support,
already at the shifted minimum and the first iterate. -/
theorem escape {B n : Nat} (abc : Diophantine.ABC 1 B) (esc : Escapes n)
    (R : Nat) (pos : 0<R) :
    ∃ N, (∃ i ≥ N, Starts n i) ∧ ∀ i ≥ N, Starts n i →
      ¬ (Supported (run n (i+1)+1) R ∧ Supported (run n (i+2)) R) := by
  obtain ⟨N,h⟩ := esc.eventually (B*(3*R)^2)
  refine ⟨N,cofinal esc N,?_⟩
  rintro i hi ⟨_,odd,_⟩ ⟨a,b⟩
  have eq : run n (i+2) = step (run n (i+1)) := run_add n (i+1) 1
  rw [eq] at b
  have bound := first_pair abc odd pos a b
  rw [Nat.pow_one,← eq] at bound
  have := h (i+2) (by omega)
  exact Nat.not_succ_le_self _ (Nat.le_trans bound this)

end Collatz.Waves
