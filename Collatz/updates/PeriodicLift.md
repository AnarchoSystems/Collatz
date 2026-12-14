# Periodic lifts of a height record

If an integer-valued sequence is periodic and its first differences have a
positive period, that difference period already preserves the original
sequence. [The checked lemma](../polymaps/PeriodicLift.lean) isolates the
periodic-height step used in the short-return discussion of
[LinearPeriod.md](../polymaps/LinearPeriod.md).

The result is conditional. It does not construct boundary records, prove their
determinism, or establish the claimed period bounds for multiplicative maps.
The linear sequence gives a checked counterexample when periodicity of the
heights is omitted.
