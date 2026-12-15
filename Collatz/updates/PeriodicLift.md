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

The [shared axiom audit](../../scripts/Audit.lean) covers this module.
