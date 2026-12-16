# Why the compensation budget alone cannot exclude cycles

[Paper construction](../../Collatz/OutsideMethods/compensation-shadow.md)
and [finite certificate](../../scripts/compensation_shadow.py).
Run python3 -B scripts/compensation_shadow.py from the root without -O.
The proof gives an infinite family with a power-of-five test divisor.
The finite example uses a different composite divisor to exercise
the same mechanism with a large tensor.

## Exact finite instance

* Least period 12480, odd count 7874. The real states lie strictly
  between 76815 and 29450362, with maximum/minimum below 384.
* The full denominator before reduction is D=2^12480−3^7874.
  The correction shares exactly Q=72554598043 with D. The remaining
  odd denominator D/Q has 12436 bits. At every rotation the correction
  is zero modulo Q and nonzero modulo D.
* The 12480 overlapping windows of length 22 have 12395 distinct
  words and sum of squared multiplicities 12650.
* For each of 110 eligible moduli from 112 to 223 the largest exit
  set at a common entry and odd count has at least 25 elements.
  The maximum of these sizes is 101.
* The largest common weight class at the three equal cuts has weights
  (2624,2625,2625) and 1603 dates. Exactly the 1603 diagonal triples
  pass out of 4119083227 possibilities. The script indexes the third
  contributions by residue, checks injectivity and exhausts all pairs
  in the first two columns. This is equivalent to checking all triples.

The generator uses a seeded search for the tail and a meet-in-the-middle
search on the first four blocks. All subsequent checks are exact integer
identities or counts. The three-cut test uses the affine equation at
actual rational orbit endpoints. Multiplying all states by D/Q also
yields an integer countermodel for a translated map. The mirror and
small +5 controls for the same coding and splice tests are in
[orbit residues](../orbit-residue-entropy/) and
[cycle splicing](../splice-syndrome/).

## Disposition

Do not sum one information charge for each rotated divisibility
condition. Rotation takes one successful test to every other.
Even high local entropy, polynomial real height, many modular exits
and a growing exact diagonal on a proper divisor can coexist with
this dependence. The unresolved step is simultaneous integrality
at the full modulus. An argument using the remaining denominator,
or one requiring additional conditions on positive integers, is
outside this counterexample. The construction concerns cycles only.
