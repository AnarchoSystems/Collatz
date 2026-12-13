import Mathlib.Data.Nat.Parity
import Mathlib.Logic.Function.Iterate
import Collatz.Core

/- Reference: google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/CollatzConjecture.lean,
   blob 247fb034609056645ee4fc26d9608037fd40e7a2 (2026-12-13).
   The standard map and conjecture statement are reproduced in substance,
   without importing the upstream unproved theorem. -/
namespace ReferenceCollatz

def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

def Statement : Prop :=
  ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1

theorem even_step (n : ℕ) (h : n % 2 = 0) :
    collatzStep n = Collatz.step n := by
  have he : Even n := ⟨n / 2, by omega⟩
  simp [collatzStep, Collatz.step, he, h]

theorem odd_step (n : ℕ) (h : n % 2 ≠ 0) :
    collatzStep (collatzStep n) = Collatz.step n := by
  have hn : ¬ Even n := by
    rintro ⟨k, hk⟩
    omega
  have he : Even (3*n+1) := ⟨(3*n+1)/2, by omega⟩
  simp [collatzStep, Collatz.step, hn, he, h]

theorem forward (n : ℕ) (h : Collatz.ReachesOne n) :
    ∃ m, collatzStep^[m] n = 1 := by
  induction h with
  | one => exact ⟨0, rfl⟩
  | @back n h ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases he : n % 2 = 0
    · refine ⟨m+1, ?_⟩
      rw [Function.iterate_succ_apply, even_step n he]
      exact hm
    · refine ⟨m+1+1, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, odd_step n he]
      exact hm

theorem backward (m n : ℕ) (h : collatzStep^[m] n = 1) :
    Collatz.ReachesOne n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    cases m with
    | zero =>
      change n = 1 at h
      rw [h]
      exact .one
    | succ k =>
      by_cases he : n % 2 = 0
      · rw [Function.iterate_succ_apply, even_step n he] at h
        exact .back (ih k (by omega) _ h)
      · cases k with
        | zero =>
          have hn : ¬ Even n := by
            rintro ⟨j, hj⟩
            omega
          simp [collatzStep, hn] at h
          omega
        | succ k =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, odd_step n he] at h
          exact .back (ih k (by omega) _ h)

theorem equivalent : Collatz.Conjecture ↔ Statement := by
  constructor
  · intro h n hn
    exact forward n (h n hn)
  · intro h n hn
    obtain ⟨m, hm⟩ := h n hn
    exact backward m n hm

end ReferenceCollatz

#print axioms ReferenceCollatz.equivalent
