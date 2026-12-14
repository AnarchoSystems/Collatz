# Four odd phases at a cycle minimum

**Paper result.** Every nontrivial positive ordinary cycle has at least
five distinct primes in its full shortcut lap. Four odd primes already
occur among its first four odd phases from the minimum. The proof
specializes the private-power argument of [R25](MOVING.md#unconditional-prime-counts)
using the exact [jump corrections](PRIME_REUSE.md). It works independently
of the alternating two-prime case in #19. No novelty claim beyond the project.

[SupportWords.lean](../optional/sieve/Sieve/SupportWords.lean) contains
Lean proofs proposed for the leading exponent bounds, third correction,
three gcd bounds and private-power criterion. The application to cycles,
the distinct-prime count, graph classification and finite descent below
are outside these declarations.

## A window independent of the period

Start at the least state x of the lap. It is odd since an even state
would halve, and x > 1 since 1 lies on the trivial cycle. Write the
first four odd phases x,y,z,w, allowing wrapping and repetitions, with

    2^a y = 3x+1,    2^b z = 3y+1,    2^c w = 3z+1.

The exponents are positive. Since y >= x, we have a=1. Since z >= x,
2^(1+b) x <= 9x+5 < 16x, so b <= 2. There is no need to bound c.

Adjacent gcds are one by `PrimeReuse.jump_coprime`. By
`PrimeReuse.reused_dvd_one` (which accepts any common divisor)
and substitution in the three equations,

    gcd(x,z) divides 5,
    gcd(y,w) divides 3+2^b <= 7,
    gcd(x,w) divides 15+2^(1+b) <= 23.

Indeed 2^(1+b+c) w = 27x + 15 + 2^(1+b). The last two
corrections are coupled, giving (5,19) or (7,23).

For each position i take D_i to be the product of its gcds with
the other three positions. In order these products are at most
115, 7, 5 and 161. If x > 161 then each phase exceeds its D_i.
If every prime power dividing that phase also divided some other
phase, every such power would divide D_i, forcing the phase to
divide D_i by unique factorization. Hence each position has a
private prime power. Two private powers cannot have the same base
since the smaller would then divide both phases. All four bases
are odd. The lap also contains 2 as a prime factor since the
shortcut step into the odd minimum must be a halving (an odd
shortcut step strictly increases). This proves the claim above 161.

The remaining 80 odd starts all drop strictly below their starting values within
37 odd jumps. This finite calculation is part of the argument.
The longest first descent is 27 to 23 in 37 jumps. Reproduction in Python:

```python
def jump(x, c):
    n = 3*x+c
    return n // (n & -n)

def descent(x):
    y = x
    for k in range(1, 38):
        y = jump(y, 1)
        if y < x:
            return k, x, y
    raise AssertionError(x)

assert max(descent(x) for x in range(3, 162, 2)) == (37, 27, 23)
```

The same local argument applies to four phases starting at a tail
minimum above 161 on escape. It gives no contradiction on escape,
where the set of primes can grow. More generally the sufficient
condition is that each phase exceed the product of the pairwise
corrections involving it. This uses the actual exponent word. For
longer windows the unrefined product can have quadratic bit length.

## Why the support graph alone stalls

Suppose only three odd primes p,q,r occur. Every odd phase in a nontrivial ordinary cycle is greater than one and coprime to 3.  Associate
to it the nonempty subset of `{p,q,r}` consisting of the primes that divide
it.  Consecutive vertices are disjoint because consecutive odd phases are
coprime.

The disjointness graph has seven vertices.  The full set `{p,q,r}` is
isolated.  The other six vertices are a triangle on the singletons, with
one leaf attached to each singleton:

| singleton | neighbours |
|---|---|
| `{p}` | `{q}`, `{r}`, `{q,r}` |
| `{q}` | `{p}`, `{r}`, `{p,r}` |
| `{r}` | `{p}`, `{q}`, `{p,q}` |

Thus the classification is uniform in the period.  Every doubleton is a leaf, so a cyclic walk entering it has
a forced spike

    {p} -> {q,r} -> {p}

up to relabelling.  Deleting these spikes leaves either a closed walk on
the singleton triangle or one singleton (the degenerate walk made only of
repeated excursions to its leaf).  Conversely, inserting any number of
the matching leaf excursions at visits to a singleton produces every
abstract closed support word. For exact support the union must contain
all three primes. This describes walks up to cyclic shift and permutation
of the prime labels. Arithmetic realizability is a further restriction.

A unit exponent with a prime reused two jumps later forces that
shared prime to be 5. Otherwise the three supports are pairwise
disjoint and hence are three different singletons. Triangle turns
can persist arbitrarily long in the graph. The window argument
handles both cases by charging all three nonadjacent pairs together.

## Controls

The trivial ordinary cycle has x=1 and a=2. The mirror cycle through
5 has odd phases 5,7 and meets the unsigned gcd bounds, but 5 never
descends. The mirror lap from 17 has odd phases 17,25,37,55,41,61,91.
It already has four odd primes in the first four phases and likewise
fails the finite descent test. The negative sign merely negates the
corrections, so absolute gcd bounds survive.

For +5, the fixed odd phase 5 violates adjacent coprimality. The
coprime +5 triangles 19,31,49 and 23,37,29 are sharper controls.
Their respective exponent words (1,1,3) and (1,2,2) give w=x=19
and w=x=23. In these rotations even the three displayed divisibilities
hold. The general correction is multiplied by 5, and the finite
descent check fails for both minima. In particular the ordinary
three-jump closure denominator 32-27=5 cancels the translation on
those controls.

## Bounded computation

As a separate finite check, every odd start `3 ≤ x ≤ 10^7` was followed
while all odd phases remained in the same box and the cumulative support
used at most three odd primes.  Repetition and the first fourth prime end
the recorded nonrepeating prefix.  This is computational evidence only.

| map | longest nonrepeating prefix | cumulative odd primes | small cycles found |
|---|---|---|---|
| `3x+1` | `49,37,7,11` | `{7,11,37}` | none except the omitted phase `1` |
| `3x-1` | `361,541,811,19` | `{19,541,811}` | `5,7` |
| `3x+5` | `85,65,25,5` | `{5,13,17}` | `5`; `19,31,49`; `23,37,29` |

The following equivalent Python loop reproduces the search above with
`jump` as defined earlier. The original enumeration used a smallest
prime factor sieve. The first maximizing path is reported in each case.

```python
from sympy import factorint
for c in (1, -1, 5):
    best, cycles = [], set()
    for x in range(3, 10_000_001, 2):
        path, primes = [], set()
        while 1 < x <= 10_000_000:
            if x in path:
                loop = path[path.index(x):]
                i = loop.index(min(loop))
                cycles.add(tuple(loop[i:] + loop[:i]))
                break
            primes.update(factorint(x))
            if len(primes) > 3:
                break
            path.append(x)
            x = jump(x, c)
        if len(path) > len(best):
            best = path
    print(c, best, cycles)
```
