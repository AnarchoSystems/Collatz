import Collatz.Shared.CofinalCover
import Collatz.PrimeReturns

namespace Collatz.TurnHits

/-- One fixed prime beats the deadline count for arbitrarily large
indices. This does not claim that it wins at every deadline. -/
theorem escape_fixed_prime_deadlines {x : Nat} (esc : Escapes x) :
    ∃ p, (p = 5 ∨ p = 7 ∨ p = 11) ∧
      ∀ m : Nat, ∃ k : Nat, m ≤ k ∧
        k < primeVisits x p (7^k * (5*x.log2 + 74)) := by
  let wins := fun (p k : Nat) => k < primeVisits x p (7^k * (5*x.log2 + 74))
  have cover : ∀ k, wins 5 k ∨ wins 7 k ∨ wins 11 k := by
    intro k
    obtain ⟨p,hp,h⟩ := escape_prime_returns (k := k)
      (t := 7^k * (5*x.log2 + 74)) esc (Nat.le_refl _)
    rcases hp with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases Collatz.Shared.cofinal_three (wins 5) (wins 7) (wins 11) cover with a | b | c
  · exact ⟨5, by decide, a⟩
  · exact ⟨7, by decide, b⟩
  · exact ⟨11, by decide, c⟩

end Collatz.TurnHits
