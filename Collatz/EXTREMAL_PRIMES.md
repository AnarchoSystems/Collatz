# Excluding the extremal three-prime cycle

This note studies a hypothetical nontrivial positive cycle of the
ordinary shortcut map whose full lap uses exactly three primes
`{2,p,q}`. The local prime-reuse identities are checked in
[PrimeReuse.lean](../optional/sieve/Sieve/PrimeReuse.lean). The finite
bookkeeping from a hypothetical cycle to the hypotheses in
[ExtremalPrimes.lean](../optional/sieve/Sieve/ExtremalPrimes.lean)
remains a paper argument.

## The extremal normal form

Write the odd phases cyclically as `x_i`, with

    2^a_i x_(i+1) = 3x_i+1.

Every odd phase exceeds one in a nontrivial cycle. Consecutive odd
phases are coprime. Hence, if only the two odd primes `p,q` occur, the
odd phases alternate pure powers of `p` and `q`; in particular their
number `m` is even. No odd phase is divisible by 3: reduce the equation
that produces it modulo 3. Thus `p,q >= 5`. Eliminating the middle
phase shows that a common divisor of `x_i` and `x_(i+2)` divides
`2^a_i+3`.

Multiplying all step equations gives

    2^E / 3^m = product_i (1 + 1/(3x_i)),
    E = sum_i a_i.

Every `x_i` is at least 5, so each factor on the right is at most
`16/15`. Therefore `2^E <= (16/5)^m < 4^m`, and

    E < 2m.                                                     (1)

Since every `a_i` is positive, (1) forces some `a_i=1`. The prime at
the source of this step is reused two phases later, so it divides
`2^1+3=5`. Thus one of `p,q` is 5.

More generally, every exponent on a step sourced at a 5-power obeys
`5 | 2^a_i+3`, hence `2^a_i = 2 (mod 5)` and `a_i = 1 (mod 4)`.
This is the residue-class normal form suggested in the issue triage,
but the stronger prime-power divisibility below is what closes the
extremal case.

Now suppose every phase supported on 5 is divisible by 25. For each
outgoing `5^u -> q^v` step, both its source and the 5-power two phases
later are divisible by 25. Hence

    25 divides 2^a_i+3.

Neither `a_i=1` nor `a_i=2` satisfies this, so every such exponent is
at least 3. Every exponent on a `q^v -> 5^u` step is at least 1.
Exactly half the steps have each type, giving `E >= 2m`, contrary to
(1). Some odd phase is consequently exactly 5. But its next ordinary
odd phase is the odd part of `3*5+1=16`, namely 1. This cannot occur in
a nontrivial cycle.

Consequently a nontrivial ordinary cycle cannot have full prime
support of size three. Together with the elementary lower bound from
PR #17, its full lap must contain at least four distinct primes: 2 and
at least three odd primes.

## Controls and scope

The mirror has the same coprimality and two-step reuse divisibility.
Its cycle `5 -> 7 -> 5` in odd phases also satisfies `E<2m`, contains
the unit exponent and contains the phase 5. It passes every step above
except the last: for the mirror, the odd part of `3*5-1` is 7 rather
than 1. Thus the final contradiction genuinely uses the `+1`
translation and separates the mirror.

For `3x+5`, consecutive odd phases need not be coprime; the cycle
`5 -> 5` in odd phases already violates the alternating normal form.
The argument does not apply to that control.

This is a cycle-only result. A finite segment of an escaping orbit has
no cyclic product identity and no reason for the two prime classes to
alternate globally.

## Bounded computation

As a separate check, enumerate every odd prime power at most `10^7`
and retain a transition when its next odd phase is another prime power
within the same bound. Among two-step chains returning to the original
prime base, the ordinary map has one chain,

    7^2 -> 37 -> 7,

and no two-step cycle. The mirror has exactly the two orientations of
its `5 <-> 7` cycle. The `+5` map has no alternating two-step chain in
this box (its one-prime cycle through 5 is intentionally excluded).
This is finite computational evidence only; it is not used in the
proof.

| map | prime-power edges | alternating two-step chains | two-step cycles |
|---|---:|---:|---:|
| `3x+1` | 103905 | 1 | 0 |
| `3x-1` | 103763 | 2 | 2 |
| `3x+5` | 138203 | 0 | 0 |

There are 665111 odd prime powers in the box. Reproduction requires
Python and SymPy:

```python
from collections import defaultdict
from sympy import primerange

B = 10_000_000
powers = {}
for p in primerange(3, B + 1):
    z, u = p, 1
    while z <= B:
        powers[z] = (p, u)
        if z > B // p:
            break
        z, u = z*p, u+1

def oddpart(n):
    a = (n & -n).bit_length() - 1
    return n >> a, a

for c in (1, -1, 5):
    edges = {}
    for x, (p, u) in powers.items():
        y, a = oddpart(3*x + c)
        if y in powers:
            q, v = powers[y]
            edges[x] = (y, a, p, u, q, v)
    chains, cycles = [], []
    for x, (y, a, p, u, q, v) in edges.items():
        if y not in edges:
            continue
        z, b, _, _, r, w = edges[y]
        if r == p and p != q:
            chains.append((x, y, z, p, q, u, v, w, a, b))
            if z == x:
                cycles.append(chains[-1])
    print(c, len(edges), len(chains), len(cycles), chains)
```
