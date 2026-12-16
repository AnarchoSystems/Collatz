# A scalar Fourier shortcut meets a prime obstruction

[Paper proof and exact assumptions](../../Collatz/OutsideMethods/edit-fibers.md).
Run python3 -B scripts/edit_fibers.py from the root. The
[script](../../scripts/edit_fibers.py) uses the finite lap and word
arithmetic in [splice_syndrome.py](../../scripts/splice_syndrome.py).

## Positive controls with actual cycles

At b=107, start 1, the least period is 106 with 53 ones. The reduced
modulus 758220738610850598278215965863 is prime. The script certifies
this recursively by checking the complete factorization of each p−1
and an element of order p−1, with trial division at the leaves.

| Input domain for one scalar test | Distinct residues certified |
| --- | ---: |
| Five rows of weights (20,21,12), 125 triples | 121 |
| All 57909 triples of total weight 53 | 57795 |
| Replacing the last 94 letters with 47 ones, lower bound | 472068369318573735712101763 |

Each number is a lower bound for exact Fourier support on that domain.
The last count uses dynamic programming. Prepend bits, rejecting
a suffix with u ones in j letters if 3^u > 2^j. The correction
of each resulting word is at most 47 times 2^93, below the prime.
The true suffix correction is also below the prime. Append the
true example to the sample if needed for a zero residue. The script
compares the counting recurrence with exhaustive enumeration through
12 bits. It does not enumerate the 94-bit words.

At b=5, start 187, period 27, d=71·14303. In the last 16 positions
keep eight ones, require the same suffix constraint, and keep the
correction modulo 71. The script finds 50 distinct full residues
in the zero fiber modulo 71 including zero modulo d. This tests the
restriction to a prime subgroup on a composite modulus.

The script also checks every nonzero frequency for moduli up to 500
coprime to six for the escape from the centered interval (−q/7,q/7)
used in the steering estimate. The sign of b does not enter this
estimate. Mirror controls for the underlying splice test are in
[the previous experiment](../splice-syndrome/).

## Why this stalls

The ordinary divisibility test itself is easy given the integer correction.
A sparse sum of characters is a particular representation of that test.
The lower bound excludes using such a sum as a cheap construction
on these samples. It does not measure circuit size or exclude other
tensor representations. The exponential statement concerns all edits,
with a large prime factor assumption. Using it on a small collection
of original phases would change the quantifiers.
