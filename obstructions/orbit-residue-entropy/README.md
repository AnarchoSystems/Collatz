# A full set of pair orientations can have one correction residue

See [the positive single-orbit result](../../Collatz/OutsideMethods/orbit-residue-entropy.md)
and [finite checks](../../scripts/orbit_residues.py). Run
python3 -B scripts/orbit_residues.py from the root.

Fix q coprime to six. Start with any m pairs from {10,01}. Append
s more such pairs, where the length s permits steering to every
residue by [paired edits](../../Collatz/OutsideMethods/edit-fibers.md).
For the prefix P and tail T the correction is

    3^s C(P) + 4^m C(T).

Choose T for each P to make this zero modulo q. The weight and
length stay fixed. Concatenate all these windows in any order.
The entire finite word is realized by one positive ordinary start,
specified modulo two to the word length. Choose the start also zero
modulo q by CRT. All window boundaries remain zero modulo q.
For total length L choose the start ≥ 2^L·3^L. Every state is then
at least 3^L. A return across a substring of length j and weight a
would require (2^j−3^a)x=C with 0 ≤ C ≤ 3^j−2^j < x. This is
impossible since the coefficient is a nonzero integer.

For each of q=5,7,11,35 the script realizes all 64 orientations of
six pairs on a single distinct ordinary segment, with respectively
3,6,4,8 compensating pairs. It explicitly checks distinctness and
the boundary congruences. These selected windows need not represent
the uniform law over all dates. The example attacks only the step
from free projected pairs to steering the whole window.

The same script checks finite two-block decoding for 50,904 starts
over b=1,−1,5 with moduli including powers of 2, powers of 3,
mixed moduli and factors of b. It checks the full-entry obstruction
at q=2^k through k=8 and reruns the small cycle controls. These finite
checks are independent of the asymptotic entropy argument.
