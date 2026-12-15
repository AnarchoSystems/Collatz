# Formalization queue

The [register](ResearchRegister.md) pins the original review baseline. The remaining rows describe open obligations, including any dependence on nonuniform constants.

## P1 • Periodic lifts of a height record

[PeriodicLift.lift](polymaps/PeriodicLift.lean) proves that a periodic integer sequence inherits every positive period of its first differences. The periods need no divisibility relation. The same file checks that the linear sequence has periodic differences while its heights have no positive period. Applying the lemma to [linear periods](polymaps/LinearPeriod.md) still requires the finite records in P2.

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
| C2 | C1 | Check FIXED_SPACE, TIMED_CYCLES, GuardedReturns and PackedReturn against exact input encodings. Check the [reader](polymaps/READER.md) and [capture](polymaps/SparseCapture.md) hypotheses before using their conclusions. |
| W1 | Collatz.SieveProof.tradeoff | Derive the entropy-rate inequality with explicit limits and quantifier order, separating fixed and varying translation. |
| W2 | BinarySubstitution | Verify finite prefix bound for direct binary substitutions including shift and effectivity. Only then test the stronger coded version. |
| W3 | [finite windows](FiniteWindow.md), [binary reader](polymaps/READER.md), [periodic tags](polymaps/PERIODIC_TAGS.md) | Match the paper conclusions to the exact Lean hypotheses, including control maps. |
| A1 | register | Traverse every remaining document by section. Split statements and dependencies, including archived obstructions, cycle reductions, ABC inputs, computational claims and mirrors. Record precise counterexamples, hypotheses and proof references. |

A disposition needs a source anchor, exact quantifiers, dependencies, reviewed Lean declaration and successful verification run or a concrete unresolved reason. For refutations preserve the witness and the original statement it negates. Never count examples or conditional fragments as the full claim.
