# Periodic lifts of a height record

If an integer-valued sequence is periodic and its first differences have a
positive period, that difference period already preserves the original
sequence. [The lemma](../polymaps/PeriodicLift.lean) isolates the
periodic-height step used in the short-return discussion of
[LinearPeriod.md](../polymaps/LinearPeriod.md).

The result is conditional. It does not construct boundary records, prove their
determinism, or establish the claimed period bounds for multiplicative maps.
The linear sequence gives a counterexample when periodicity of the
heights is omitted.

## Standalone axiom check

Lean imports must precede commands. The shared audit already contains
commands, so its append-only suffix cannot import this module. After
building the library, run the following from the repository root.

```sh
lake env lean --stdin <<'LEAN'
import Collatz.polymaps.PeriodicLift
#print axioms Collatz.Polymaps.PeriodicLift.lift
#print axioms Collatz.Polymaps.PeriodicLift.linear_increment_period
#print axioms Collatz.Polymaps.PeriodicLift.linear_not_periodic
LEAN
```
