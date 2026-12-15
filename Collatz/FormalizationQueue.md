# Formalization queue

Research direction of 14 December 2026. Preserve exact claims, including nonuniform constants. Each item below is an issue specification, not an accepted theorem. Links in the [register](ResearchRegister.md) pin the baseline. Split a row at its first independent obligation. Each PR addresses one module and has a distinct research update.

## P1 • Periodic lifts of a height record

For z : ℕ → ℤ with positive period m and increments of positive period p, prove z(i+p)=z(i) for every i. No divisibility between periods. Include the counterexample z(i)=i without periodic heights. This extracts the short-return argument of LinearPeriod.md. A conditional result only, with the finite record construction left to P2.

Candidate Std proof for testing, **unverified**. The second hypothesis is equivalent to periodic first differences by rearranging.

```lean
import Std

namespace Collatz.Polymaps.PeriodicLift

theorem lift (z : Nat → Int) (m p : Nat) (hm : 0 < m)
    (period : ∀ i, z (i + m) = z i)
    (inc : ∀ i, z (i + 1 + p) - z (i + p) = z (i + 1) - z i)
    (i : Nat) : z (i + p) = z i := by
  have fixed : ∀ j, z (j + p) - z j = z p - z 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := inc j
      change z (j + 1 + p) - z (j + 1) = z p - z 0
      omega
  have many : ∀ k : Nat, z (k * p) = z 0 + (k : Int) * (z p - z 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Int.natCast_succ, Int.add_mul, Int.one_mul]
      have h := fixed (k * p)
      omega
  have back : ∀ k : Nat, z (k * m) = z 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, period, ih]
  have h := many m
  rw [Nat.mul_comm m p, back] at h
  have hz : (m : Int) * (z p - z 0) = 0 := by omega
  have hd : z p - z 0 = 0 := (Int.mul_eq_zero.mp hz).resolve_left (by omega)
  have hi := fixed i
  omega

end Collatz.Polymaps.PeriodicLift
```

## Remaining dependency order

| ID | Depends on | Exact next obligation and stopping condition |
|---|---|---|
| P2 | P1 | Construct the two boundary records in LinearPeriod.md, prove deterministic first returns below the short-return cap, derive NUS only in the no-crossing case. |
| P3 | P2 | Prove opposite crossings force two fixed phases. Separate unbalanced drift from the balanced progression lift and prove both inclusions of the spectrum. |
| P4 | ModFour.stage | Link the actual 540 table to stage states and exclude every earlier return on 9^n. Independently test least periods, transient, then both full limit sets. |
| P5 | ParityStrips | Prove the one-phase strip theorem with explicit bounds before comparing k=2. Include all cofactor changes. |
| R1 | TwoPhase | Prove the nonexpanding decision test, leaving expanding nonintegral slope explicit. Compare survivor counts with actual positive seeds in RationalSurvival, SurvivalPaths, CeilingTransfer and TransferTail. |
| S1 | SupportCost | Prove normalized-class equivalence and gcd separation, then packing and the closed-path estimate. Preserve the variable-valuation counterexample. |
| S2 | S1 | Compare fixed ratio and fixed rank hypotheses in RegisterTime, SignedSidon, RatioProducts and TRANSLATED_VISITS. State external unit-equation input explicitly. |
| C1 | TwoPrimeTarget | Define source machine semantics, reachability-preserving simulation and the clock/reset least-period argument separately. Test the one-prime converse. |
| C2 | C1 | Check FIXED_SPACE, TIMED_CYCLES, GuardedReturns and PackedReturn against exact input encodings. Resolve deferred reader and capture proposals before using their conclusions. |
| W1 | Collatz.SieveProof.tradeoff | Derive the entropy-rate inequality with explicit limits and quantifier order, separating fixed and varying translation. |
| W2 | BinarySubstitution | Verify finite prefix bound for direct binary substitutions including shift and effectivity. Only then test the stronger coded version. |
| W3 | #47, #52, #67 and remaining deferred work | Reuse exact diffs and manager feedback. Check for supersession before reopening. Preserve control maps and issue scope. |
| A1 | register | Traverse every remaining document by section. Split statements and dependencies, including archived obstructions, cycle reductions, ABC inputs, computational claims and mirrors. Record precise counterexamples, hypotheses and proof references. |

A disposition needs a source anchor, exact quantifiers, dependencies, reviewed Lean declaration and successful verification run or a concrete unresolved reason. For refutations preserve the witness and the original statement it negates. Never count examples or conditional fragments as the full claim.
