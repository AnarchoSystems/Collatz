# Shared mathematics

Keep definitions and lemmas used across research directions here, grouped
by mathematical subject. Document the assumptions and link the applications.
Keep specialized arguments near their results. Preserve historical theorem
names and definitions when extracting shared machinery.

## Order combinatorics

* [CofinalCover.lean](CofinalCover.lean) (PR #156, formal-pending, not
  compiled here): `Collatz.Shared.cofinal_three`. If three predicates
  cover ℕ, one of them holds cofinally. Proof: past the failure cutoffs
  i and j of the first two predicates, every index m+i+j satisfies the
  third. This is orbit-independent and needs no monotonicity. It is meant
  to upgrade "for each k some p ∈ {5,7,11}" statements such as
  `Collatz.TurnHits.escape_prime_returns` (Collatz/PrimeReturns.lean)
  to one fixed p along a cofinal set of k. Application:
  `Collatz.TurnHits.escape_fixed_prime_deadlines`
  ([CofinalReturns.lean](../CofinalReturns.lean), note
  [cofinal-returns](../updates/cofinal-returns.md), formal-pending).
  Open obligation: compile both modules.
