# Three-odd-prime support words

This note classifies the support words of a hypothetical nontrivial
ordinary cycle whose full lap uses exactly four primes `{2,p,q,r}`.
It concerns cycles only.  A finite segment of an escaping orbit need not
close, so neither the cyclic support word nor the product exponent window
used below is available there.

The finite graph statements and the three-odd-phase exclusion are checked
in [SupportWords.lean](../optional/sieve/Sieve/SupportWords.lean).  The
passage from orbit values to their prime-support vertices remains paper
bookkeeping.  The local arithmetic inputs `jump_coprime`,
`reused_dvd_one` and `chain_reused_dvd` are checked in
[PrimeReuse.lean](../optional/sieve/Sieve/PrimeReuse.lean).

## The complete support graph

Every odd phase in a cycle is greater than one and coprime to 3.  Associate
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

Thus the classification is uniform in the period, rather than a list of
short words.  Every doubleton is a leaf, so a cyclic walk entering it has
a forced spike

    {p} -> {q,r} -> {p}

up to relabelling.  Deleting these spikes leaves either a closed walk on
the singleton triangle or one singleton (the degenerate walk made only of
repeated excursions to its leaf).  Conversely, inserting any number of
the matching leaf excursions at visits to a singleton produces every
closed support word.  `full_support_isolated`,
`through_doubleton_backtracks` and `singleton_core_is_triangle` check the
local finite-graph facts behind this reduction.

## Reuse versus triangle turns

For three consecutive supports `U_i,U_(i+1),U_(i+2)`, exactly one of the
following occurs.

1. The endpoint supports overlap.  A prime is reused after two odd jumps,
   and `reused_dvd_one` gives

       p divides 2^a_i + 3.

2. The endpoint supports are disjoint.  Then all three supports are the
   three different singletons.  This is checked by
   `nonreuse_is_singleton_triangle`.

Consequently a unit exponent has a sharp dichotomy: either its source
prime is reused and equals 5, or it lies at a turn through all three
singleton vertices.  The product estimate from the extremal-prime case,
`E < 2m`, only supplies at least one unit exponent.  It does not decide
which side of this dichotomy occurs.  This is the exact point where the
two-odd-prime argument stops extending.

The obstruction is not an artefact of a short search.  Triangle walks can
have arbitrary length, and the exponent word `(1,2,2)` repeated has average
`5/3`, strictly between `log_2(3)` and 2.  Hence both coarse cycle exponent
bounds are compatible with arbitrarily long runs of triangle turns.

## The translation controls

The `3x+5` map realizes the two positive compositions of total exponent
five as genuine singleton-triangle cycles:

    19 -[1]-> 31 -[1]-> 49 -[3]-> 19,
    23 -[1]-> 37 -[2]-> 29 -[2]-> 23.

Their odd-prime supports are respectively `{19},{31},{7}` and
`{23},{37},{29}`.  Consecutive phases are coprime, every two-step and
three-step prime-reuse divisor condition holds, and `E/m=5/3<2`.
Thus support disjointness, the exponent budget and the unsigned correction
divisibilities do not by themselves distinguish the ordinary map.

For a three-odd-phase ordinary cycle the same product window forces
`E=5`.  The six cyclically positioned positive compositions are

    (1,1,3), (1,2,2), (1,3,1), (2,1,2), (2,2,1), (3,1,1).

Substitution in the three ordinary step equations gives an inconsistent
integer linear system in every case.  `no_three_odd_phase_cycle` checks
this arithmetic.  Equivalently, the global closure denominator is
`2^5-3^3=5`: the `+5` translation cancels it in the displayed controls,
whereas `+1` does not.  This rules out the shortest singleton-triangle
core for the ordinary map, but it gives no uniform control for longer
closed walks, whose denominator and correction both vary with the entire
parity word.

The mirror has the same unsigned reuse constraints.  Its `5 <-> 7` odd
cycle belongs to the earlier two-odd-prime case rather than this graph.
The sign of its global closure correction is reversed; no claim in this
note applies the ordinary three-phase exclusion to it.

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

The exhaustive program used a smallest-prime-factor sieve and the following
inner loop for every odd start and each `c` in `{1,-1,5}`:

```python
seen, primes, path = set(), set(), []
x = start
while 1 < x <= 10_000_000 and x not in seen:
    new = primes | set(distinct_prime_factors_from_spf(x))
    if len(new) > 3:
        break
    seen.add(x)
    primes, path = new, path + [x]
    n = 3*x + c
    x = n >> ((n & -n).bit_length() - 1)
```

The search does not turn a bounded absence into a proof.  Its useful output
is the pair of exact `+5` triangle controls: they identify the missing
estimate as global control of the ordinary closure divisor
`2^E-3^m` against the parity-word correction, uniformly over the infinite
family of triangle walks with pendant excursions.
