# A fixed prime at cofinally many escape deadlines (PR #156)

**Formal-pending.** Lean module [CofinalReturns.lean](../CofinalReturns.lean),
theorem `Collatz.TurnHits.escape_fixed_prime_deadlines`. Not compiled here.

## Statement

Write h = floor(log₂ x) and D(k) = 7^k (5h + 74). Here primeVisits x p t
counts the shifted observations target(run x i), for i < t, that are
divisible by p ([PrimeReturns.lean](../PrimeReturns.lean)). If x escapes,
then

    ∃ p ∈ {5,7,11}  ∀ m  ∃ k ≥ m :  k < primeVisits x p (D(k)).

`escape_prime_returns` gives the weaker order ∀k ∃p.

## Proof

Apply `escape_prime_returns` with t = D(k). For every k, one of the three
predicates W_p(k) : k < primeVisits x p (D(k)) holds. By
[`Collatz.Shared.cofinal_three`](../Shared/CofinalCover.lean), one of
them holds cofinally. No monotonicity in k is used.

## Scope

* **Escape only.** There is no cycle content.
* **Shifted observations.** Even states are observed as y+1, so this is
  not divisibility of the orbit values themselves.
* **Not eventual dominance.** The fixed p wins only along an unspecified
  cofinal set of k, and the gaps between these k are not bounded.
* **Controls.** The deadline estimate is the only orbit input. The
  mirror and +5 are not tested. Nothing is excluded.
* **Open.** Compile the module.
