# Can modular tests be combined into a cheap diagonal?

[Target and cost model](../../Collatz/OutsideMethods/tensor-windows.md).
Run python3 scripts/tensor_windows.py with Python 3.10+ without -O.
The [script](../../scripts/tensor_windows.py) tests two panels of
50 networks, five common to both. These are variants of one approach.

Take N=128 dates. At the AB edge compare a feature of the middle
state modulo a, at BC and CA compare a feature of the last window's
start modulo b and c respectively. Each party can obtain the required
states by decoding its own start and advancing if necessary. A vertex
emits all local basis vectors satisfying both incident edge labels.
Hence each accepted triple has coefficient one. Every diagonal is
accepted. The 50 ordered dimension triples in [5,24]^3 maximize
the smallest pair product, then the full product, breaking ties
lexicographically under (abc)^2 < N^3. This tests below the leading
cost benchmark at finite size, where the asymptotic theorem alone
does not decide anything.

The first panel uses state residues. The second uses five triples
each for state, binary parity word (earliest bit least significant),
affine correction, sum of input states, final state, endpoint product,
initial square plus word, word plus correction, area plus word and
initial state plus three to the odd count. All features use k steps.

| sample | k | state panel | mixed panel | union |
| --- | --- | --- | --- | --- |
| 837799, ordinary | 31 | 296 | 1257 | 248 |
| positive factory, t=485, a=306 | 510 | 100 | 863 | 89 |
| negative factory, t=1054, a=665 | 1080 | 8 | 1086 | 8 |

Each entry is the minimum over networks of the number of **private**
off-diagonal accepts, rejected by every other network in that column.
Factory words have cumulative odd counts floor(ja/t) after j steps,
translation 2^t−3^a and initial state the full correction. The script
checks the actual parities, first return, column uniqueness and decoding.
It separately tests decoding on the mirror cycles through 5 and 17
and the +5 cycles through 5 and 23. The ordinary sample is finite.

## Quantitative obstruction, independent of the preprint

For K networks with at least r private errors each, use arbitrary real
coefficients λ_j. Write d_j for distance to 2^q Z, q ≥ 1, of λ_j.
After subtracting any entrywise multiple of 2^q, the squared residual
from the desired diagonal is at least

    r sum d_j² + N max(0,1−sum d_j)² ≥ N r/(r+NK).

Private entries give the first term. All diagonals have the same
coefficient sum, at distance at least 1−sum d_j from 1 modulo 2^q.
Cauchy and a one-variable quadratic give the last inequality.
Thus even for K=95 on the ordinary sample the relative Frobenius
error is at least √(248/(248+128·95)), exceeding 14%. No denominator
restriction is needed. This is a finite obstruction to the listed
span only. It gives no uniform asymptotic estimate for other networks.
