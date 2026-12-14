# One loop, three dynamical outcomes

**Paper calculation.** Three fixed positive multiplicative residue maps
agree except at one control label. On the same starting integers they
give an exponential least period, an exponential transient to 1, or
escape with large fluctuations. All three execute the same simple
arithmetic. Their times on these seeds are easy to calculate in binary.

## Complete table

An even integer halves. Use counter primes 3, 5, 7, 11 for fuel F,
backup B, active count A and scratch D. The label primes are

    H=13, O=17, R=19, C=23, S=29, E=31, Z=37.

On an odd integer x require exactly one label prime q dividing x
and require q² not to divide x. Otherwise fix x, in particular 1.
Set k=x/q. Each entry below gives **half** the output, so the actual
output is twice the displayed odd integer. The next step always halves.
One transition therefore costs two iterates. All guards are determined
modulo

    M = 2·3·5·7·11·(13·17·19·23·29·31·37)².

| Label | Guard | True | False |
| --- | --- | --- | --- |
| H | 3 divides k | 17·5·(k/3) | 23k |
| O | 7 divides k | 17·121·(k/7) | 19k |
| R | 11 divides k | 19·7·(k/11) | 13k |
| C | 7 divides k | 23·(k/7) | 29k |
| S | 5 divides k | 29·3·(k/5) | 31·7k |
| Z | 3 divides k | 37·(k/3) | k |

At E choose exactly one of the following rules for the entire map.

* Return gives 13k.
* Sink gives 37·(k/7) when 7 divides k, and 37k otherwise.
* Grow gives 13·3k.

The table covers malformed inputs too. Every division is exact on its
class. The selected label and all guards are read from x without any
factorization beyond the fixed primes. No auxiliary program or input
parameter is part of the map.

## Counting transitions

Start at x_n = 91·3^n, for n ≥ 0, with H, F=n, A=1 and B=D=0.
At H after j completed rounds one has F=n−j, B=j, A=2^j and D=0.
Indeed H transfers one fuel unit to backup. For a=2^j the O loop
moves a units to scratch at rate two, then R returns 2a units at
rate one. Including both exit tests that costs

    1 + (a+1) + (2a+1) = 3a+3.

For j=0 through n−1 the sum is 3(2^n−1)+3n. The empty H test costs
one. C clears the active counter in 2^n+1 transitions including exit.
S restores fuel and puts one unit in A in n+1 transitions including
exit. One E transition finishes the stage. Its total cost is

    L(n) = 4·2^n + 4n + 1.

* **Return.** The least period is 2L(n). Earlier H visits have strictly
  less fuel, other odd labels differ and even states cannot equal x_n.
* **Sink.** E reaches the odd state 37·3^n. Z drains n units and exits
  via 2 to 1. No previous odd state lacks a label. Thus the exact
  transient to the fixed point is 2(L(n)+n+1).
* **Grow.** E reaches x_(n+1) in 2L(n) steps from x_n. Starting at
  x_0, stage n begins at t_n = 2 Σ_{j<n} L(j) = Θ(2^n).
  F+B=n throughout the stage until the last transition. Thus every
  value there is at least 3^n and the starting value is 91·3^n.
  The stage minimum is Θ(t_n^(log₂ 3)). At C entry one sees
  23·5^n·7^(2^n). No counter ever exceeds 2^n+n in the stage.
  Consequently the stage maximum is 2^Θ(t_n). In bits the minima
  are Θ(log t_n) and maxima Θ(t_n). Since t_(n+1)/t_n tends to two,
  the same orders apply at the times attaining these extrema. The
  whole orbit tends to infinity, but log(value at time t)/t has liminf zero
  and positive limsup.

The bit length of the seed is n log₂ 3 + O(1). The exponential times
above follow from counting, independently of any hardness hypothesis.
As a computational check, direct integer iteration of the table for
0 ≤ n ≤ 10 matched all 33 predicted first hits. At n=10 the three
counts are 8274, 8296 and 8274, respectively.

### A second scale

One more fixed layer gives double-exponential least periods. In the
return version use the first doubling stage up to entry at C. Freeze
its B=n and move all A=2^n units into fuel for a disjoint copy of the
loop, initially giving that copy one active unit. Give each copy fresh
labels and counters. Replace the inner E by a jump to its Z as in
the sink version. Replace the inner Z exit by a jump back to the
outer S instead of deleting the label. The transfer into inner fuel
costs 2^n guarded moves and one exit. The inner computation uses
L(2^n)+2^n+1 transitions, returns all inner registers to zero, and
then the outer S and E restore the seed. No earlier H matches.
This finite table extension has least period Θ(2^(2^n)) using
the same residue compilation and still only Θ(n) input bits.

## What changes with the map class?

For a fixed positive multiplicative map with denominators powers of
one prime p, periods are uniformly bounded. Here is a paper consequence
of the structure behind [OnePrime](OnePrime.lean). Write each value
as p^e u with u prime to p. Along a cycle u is constant by divisibility.
Start at minimum e. Record u modulo the fixed modulus m and p^e modulo
m. At offset h ≥ 0 above that minimum the branch is determined by
these two residues and p^h mod m. The exponent displacement is fixed
by the branch. Hence cycles with the same recorded pair have identical
offsets until the first return to zero, which is exactly the least
period. There are finitely many pairs. This argument bounds the number
of possible periods, without bounding each period by the number of pairs.

For comparison, [tri_periodic](POLYMAPS.md) gives a single quadratic
odd rule x(x+1)/2 with cycles through y=2^e−1, e ≥ 1. Its least
period e+1 is just one multiplication by 2^e followed by e halvings.
There is no simulation needed. The doubling example needs several
denominator primes and independently tested labels. The ordinary,
mirror and +5 rules have neither that table nor the triangular
divisibility invariant. No bounds for those maps follow.

The prime-register method is standard, see the
[FRACTRAN literature](https://arxiv.org/abs/0903.4366) and
[Kurtz–Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf).
This worked example concerns explicit times and escape rates.
The [universal wrapper](https://github.com/AnarchoSystems/Collatz/issues/51)
addresses a different question about arbitrary computations.
