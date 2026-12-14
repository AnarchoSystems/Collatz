# A quadratic time bound for visits to one shifted register

[ShiftedGap.lean](../../optional/sieve/Sieve/ShiftedGap.lean)
uses Std. Times count ordinary shortcut steps, including the
halving steps. Neither the starting height nor a bound on
intervening states appears in the estimate.

## Checked statements

Write x_i for the shortcut trajectory. Suppose m observations at
strictly increasing times t_i ≤ T satisfy

    x_(t_i) = s + p^(j_i)

with pairwise distinct natural exponents j_i and a fixed integer
base p≥2. The exponents need not be increasing and p can be
composite. Let s be a natural number with s+1 ≤ 2^B. Assume
`Nonreturn s`, meaning that starting at s itself never gives s
again at positive time. Then `quadratic` proves

    (m−B−1)² ≤ 8T+1

with natural subtraction. For s=5 take B=3. Here `five` proves
the nonreturn hypothesis by the checked calculation run 5 4=1
and `cycle_trivial`. More generally `reaches_one` suffices for
any s>2 with a verified trajectory to 1.

### Why the tag itself must return in the exceptional case

Suppose run (s+u) h = s+v and d divides both u and v.
The stronger common-divisor statement `separation` is

    run s h = s   or   d ≤ (s+1) 3^h.

Take the actual parity word w of s+u, with a odd steps and
correction C. The [affine identity](../Normalized.lean) gives

    2^h s + 2^h v = 3^a s + C + 3^a u.

Both 3^a and C are at most 3^h by induction on the word.
If d exceeds the threshold, the two expressions 2^h s and
3^a s+C are equal modulo d and both smaller than d. Equality
forces s to follow w by [Family.realize](../Family.lean),
which reconstructs every intermediate parity from the integral
endpoint equation. Applying `Family.returns` then gives the
actual return. This step matters because w was observed at s+u.

### Counting visits

For d=p^K, nonreturn and h>0, `gap` gives K ≤ B+2h using
3^h ≤ 4^h. Thus two observations with j_i≥K are separated
by at least (K−B)/2 steps. For K>B, assign a distinct slot
to each observation by using j_i below K and otherwise using

    K + floor(2 t_i / (K−B)).

The two ranges are disjoint. The latter slots increase strictly
between any two observations of that kind. Counting slots gives
`count_visits` for every K, including the trivial case K≤B,

    (m−K−1)(K−B) ≤ 2T.

With n=m−B−1 in natural subtraction, set K=B+floor(n/2).
The checked balancing argument uses n² ≤ 4 floor(n/2) ceil(n/2)+1.

## Consequences and controls

**Escape.** On an escaping path all states are distinct. Visits
to this register through time T number at most B+1+√(8T+1).
This constrains the elapsed time for an encoding with these
distinct payloads. It does not bound the minimum reached in
a gap, rule out escape or establish hardness of a decision problem.

**Cycles.** The same count applies to the distinct states on one
simple lap, taking T one less than the shortcut period. Additional
laps repeat exponents and cannot be counted by this argument.
A nonperiodic tag can still occur as an offset on a cycle.

**Changing the rule.** The inference from a vanishing difference
to a tag return explains why the nonreturn test is essential.
At the same tag 5, `controls` checks the mirror return after
three steps and the +5 return after two. In fact for all n≥0,

    mirror       5 + 8n  →  5 + 9n     in three shortcut steps,
    translation  5 + 4n  →  5 + 3n     in two shortcut steps.

Taking n=2^K gives arbitrarily large common powers of two at fixed
time. These are tests of the common-divisor step. They do not
assert that the two payloads are powers of the same base.
The difference between the examples is the actual fate of 5.
The general separation theorem in this module is for +1.

This is a one-register counterpart to [#70](https://github.com/AnarchoSystems/Collatz/issues/70)
and its [paper count](https://github.com/AnarchoSystems/Collatz/pull/71).
It avoids logarithmic forms. The [variable-gap argument](https://github.com/AnarchoSystems/Collatz/pull/65)
addresses depth between visits and allows several primes and tags.
