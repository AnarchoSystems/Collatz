import Std

namespace Collatz.Shared

/-- A finite cover by three predicates has a cofinal member.
No monotonicity of the predicates is required. -/
theorem cofinal_three (A B C : Nat → Prop)
    (cover : ∀ n, A n ∨ B n ∨ C n) :
    (∀ m, ∃ n, m ≤ n ∧ A n) ∨
    (∀ m, ∃ n, m ≤ n ∧ B n) ∨
    (∀ m, ∃ n, m ≤ n ∧ C n) := by
  classical
  by_cases a : ∀ m, ∃ n, m ≤ n ∧ A n
  · exact Or.inl a
  by_cases b : ∀ m, ∃ n, m ≤ n ∧ B n
  · exact Or.inr (Or.inl b)
  obtain ⟨i, hi⟩ := Classical.not_forall.mp a
  obtain ⟨j, hj⟩ := Classical.not_forall.mp b
  right
  right
  intro m
  refine ⟨m + i + j, by omega, ?_⟩
  rcases cover (m + i + j) with ha | hb | hc
  · exact False.elim (hi ⟨m + i + j, by omega, ha⟩)
  · exact False.elim (hj ⟨m + i + j, by omega, hb⟩)
  · exact hc

end Collatz.Shared
