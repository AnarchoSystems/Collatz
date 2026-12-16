# Testing integrality with a few low-precision rotations

[Paper proof and limits](../../Collatz/OutsideMethods/quarter-gap.md).
Run python3 -B scripts/quarter_gap.py from the repository root.
The [script](../../scripts/quarter_gap.py) uses integer comparisons
throughout the certificates. Only the displayed peaks use floats.

* The gap equivalence passes 25,644 cases for positive-weight
  contracting words through length 12 at b=1,5,13,35.
* At half-lengths 65 and 485 the two exceptional positions are
  exactly zero and the half-length. The peak distances are about
  0.251433 and 0.250128. For the latter the nonintegral and integral
  examples have the same primitive word and b=1 modulo 25945920.
  The examples differ in b itself.
* The bin collision at period 16 uses nonuniform tolerances with
  reciprocals 4,8,5,6. The test verifies both laps directly, agreeing
  at every probe, with both translations congruent to 1 modulo 210.
* The unit-translation padding examples are checked through m=1000
  at six selected lengths. The argument for every m is in the note.

The mirror through 5 has product 9/8 and is outside the contracting
argument. The +5 cycle through 23 is a contracting integral control,
covered by the short-word loop. The method uses a closing equation
and gives no escape criterion.

**Disposition.** Quarter precision at every rotation is sufficient.
Using the same tolerance at a sublinear number of positions cannot
give a universal translation-blind oracle for large denominators.
Uniform sampling also misses sparse defects at b=1. These statements
do not exclude a word-dependent way to identify a failing rotation
using the exact translation one. Any claim of that strength needs
additional arithmetic input. No optimal threshold is claimed for
the restricted unit-translation family.
