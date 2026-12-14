# Exact prime reuse between odd phases

[PrimeReuse.lean](../optional/sieve/Sieve/PrimeReuse.lean) keeps the
additive correction that the height-only prime counts discard. The Lean
statements are unconditional and use standard axioms only.

## Local identities

Write consecutive odd phases of the `3x+c` map as

    2^a y = 3x+c.

Then `jump_gcd_dvd` proves `gcd(x,y) ∣ c`; for odd `x`, `jump_gcd_eq`
sharpens this to `gcd(x,y)=gcd(x,c)`. In particular consecutive
odd phases for `c=1` are coprime (`jump_coprime`). If both exceed one,
their combined prime support has at least two elements
(`jump_distinct_primes`). A return with only one odd
phase satisfies

    2^a x = 3x+1,

and `one_odd_return` proves `x=1` and `a=2`.

For two jumps

    2^a y = 3x+c,       2^b z = 3y+c,

`two_jump` gives the exact identity

    2^(a+b) z = 9x + c(2^a+3).

Thus a prime dividing both `x` and `z` divides `c(2^a+3)`
(`reused_dvd`). For the ordinary map it divides `2^a+3`
(`reused_dvd_one`). This is stronger information than the estimate
`gcd ≤ 3^gap` used in the dyadic count.

For a chain `X_0,...,X_k`, let `A_i` be its successive exponents and

    E_k = sum_{i<k} A_i,
    C_0 = 0,
    C_(k+1) = 3 C_k + 2^E_k.

The checked statements `chain_identity` and `chain_reused_dvd` are

    2^E_k X_k = 3^k X_0 + c C_k,
    p ∣ X_0, p ∣ X_k  =>  p ∣ c C_k.

So every reuse of a prime is certified by one exact correction. The
remaining difficulty is controlling the many possible corrections
created by different parity words.

## Consequences for a hypothetical cycle

The following deductions are on paper. The local ingredients above are
Lean-checked, while the cyclic bookkeeping is not included in this module.

In a nontrivial positive `3x+1` cycle every odd phase exceeds one. A lap
with one odd phase is the trivial lap by `one_odd_return`, so there are at
least two odd phases. Consecutive phases are coprime and therefore supply
at least two distinct odd primes. The cycle identity has
`2^E > 3^m`, where `m` is the number of odd phases. Since every jump has
exponent at least one and `2^m < 3^m`, some exponent is at least two.
The corresponding shortcut lap contains an even state and hence the prime
2. Therefore every nontrivial positive cycle has at least three primes in
its full lap.

Also, 3 divides no odd phase after an odd jump, since
`2^a y = 3x+1` modulo 3. Hence the two odd primes are at least 5 in the
extremal three-prime case. If the full lap uses exactly `{2,p,q}`, an odd
phase using both `p` and `q` would have to be followed by an odd phase
coprime to both, hence by 1. Thus the odd phases are alternating pure
powers of `p` and `q`, their number is even, and each reuse two phases
later satisfies the divisor condition `p ∣ 2^a+3` or `q ∣ 2^a+3`.
This is a rigid normal form, but no contradiction with it is known.

## Controls and scope

The mirror has equations `2^a y+1=3x`. The checked lemmas
`mirror_jump_coprime`, `mirror_two_jump` and `mirror_reused_dvd` show
that it has the same unsigned constraints for one and two jumps. No
arbitrary-chain mirror lemma is claimed here. Its odd-phase cycle

    5 -> 7 -> 5

attains the extremal pattern. The odd phases are the alternating prime
powers 5 and 7, with `2*7+1=3*5` and `4*5+1=3*7`. The reused prime 5
divides `2^1+3`. Any global exclusion must therefore use the sign of the
cycle correction. For an ordinary positive cycle `2^E-3^m>0`; for a
positive mirror cycle the inequality is reversed.

For `3x+5`, coprimality genuinely fails. The checked control
`five_control` records `4*5=3*5+5` and `gcd(5,5)=5`, corresponding to
the lap `5 -> 10 -> 5`. In general the local gcd and the reused-prime
correction may retain factors of the translation `c`.

These facts constrain cycles. On escape they apply to each finite chain
but do not bound how many different corrections or primes may appear.
No earlier consecutive-odd-phase coprimality lemma was found in
`MOVING.md` or the existing Lean modules before this module was added.
The sign-sensitive extremal follow-up is [issue #18](https://github.com/AnarchoSystems/Collatz/issues/18).
