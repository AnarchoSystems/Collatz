# Four regimes modulo 540

**Paper results on specified starts.** Four positive multiplicative
residue maps halve evens and fix 1. On the same seeds x_n=9^n,
n≥1, one has least period 2n+2 and another takes n²+3n steps to
reach 1. The other two escape. Starting from 9 their normalized
logarithms have the following full sets of subsequential limits,
using natural logs.

| Map | Quantity | Limit set |
| --- | --- | --- |
| Increment | log(x(t))/√t | [log 5, log 9] |
| Double | log(x(t))/t | [(log 5)/3, log 3] |

Here x(t) denotes the state at time t. We analyze only the indicated
orbits. In particular these examples do not classify decidability
for every table with this modulus.

## Complete rules and minimal moduli

Use d=1 except in Double where d=2. For odd x use the following
multipliers, fixing every unmatched input.

| x modulo 4 | Additional condition | Multiplier |
| --- | --- | --- |
| 1 | 9 divides x | 5/9 |
| 1 | 3 does not divide x and 5 divides x | 3 |
| 3 | 5 divides x | 9^d/5 |
| 3 | 5 does not divide x | endpoint below |

At the endpoint use 1/3 for Return and Double when 3 divides x,
1/27 for Drain when 27 divides x, and 3 for Increment. Fix the
input when a divisibility guard fails. All guards are read modulo
540=4·27·5 and ensure exact division.

In fact the least multiplier-table modulus is 540 for Drain and
180 for each other map. The upper bounds follow from the tests.
For the lower bounds, every reduced denominator used must divide
any modulus m, by taking two successive representatives of the
class. The denominators 9 and 5 occur at 9 and 15, and 27 occurs
for Drain at 27. Also 4 must divide m. Otherwise the odd part u of
m is divisible by 45, and u and 3u coincide modulo m but lie in
opposite odd classes modulo 4. Their multipliers are 5/9 and 9^d/5
in some order, a contradiction.

## One stage

On x=3^i 5^j, the residue modulo 4 is (−1)^i. A general odd cofactor
could change this reading. Write configurations as (i,j).
From x_n the successive states are

    time r,         0≤r≤n       (2(n−r), r)
    time n+1+r,     0≤r≤n       (1+2dr, n−r).

Indeed the first leg exchanges 9 for 5 until the 3-exponent is
zero. The turn multiplies by 3. Now each return step exchanges 5
for 9^d, preserving oddness of the 3-exponent until the 5-exponent
is zero. The endpoint acts on 3·9^(dn). The stage lasts 2n+2
steps, all on odd integers, and ends as follows.

| Rule | Next parameter |
| --- | --- |
| Return | n |
| Drain | n−1 |
| Increment | n+1 |
| Double | 2n |

Only the starting state on the first leg has j=0. The return leg
has odd i throughout. Hence Return has the stated least period.
No pre-endpoint state is 1, so Drain first hits 1 after

    Σ_(h=1)^n (2h+2) = n²+3n

steps and has exactly that transient. The starting bit length is
floor(n log₂ 9)+1. Thus the least periods are linear in seed bit
length and the draining times quadratic. The input-dependent times
follow from arithmetic alone.

**Computational check.** Direct iteration of the integer table for
1≤n≤64 matched every displayed state and endpoint in 256 stages,
and the first hit of 1 in all 64 draining runs. The formulas above
give the argument for arbitrary n.

## Escape at two scales

In both growing cases the minimum of stage n is 5^n. The first
leg decreases to that value, the turn multiplies by 3 and the
second leg increases. Both trajectories therefore tend to infinity.

Starting at 9, Increment enters stage n at time n²+n−2. During
the stage √t/n tends uniformly to 1. Write s=r/n in the two
displayed legs. Dividing the logarithm by n gives respectively

    (1−s) log 9 + s log 5,
    (log 3)/n + (1−s) log 5 + s log 9.

The meshes become dense in [0,1], so every point of the stated
interval occurs as a limit and no other limit is possible.

Double enters stage n=2^k at time 2(n−1)+2k, summing the earlier
stage lengths. Here k/n tends to zero. On the first and second
legs respectively, log(x(t))/t differs uniformly by o(1) from

    ((1−s) log 9 + s log 5) / (2+s),
    ((1−s) log 5 + s log 81) / (3+s).

The first decreases from log 3 to (log 5)/3. The second increases
back to log 3, since 3 log 81 > 4 log 5. Again the dense meshes
give the entire closed interval. The turn and endpoint are covered
by the two leg formulas and the next stage start. Starting at any
fixed x_n changes the time origin for Increment. For Double the
successive parameters are n·2^k and the elapsed time to that
stage is 2n(2^k−1)+2k, giving the same limits.

If x(t+P)=c x(t) eventually for fixed P≥1 and c>0, then
log(x(t))/t tends to (log c)/P by splitting into P phases. Double
contradicts convergence. Increment would require c=1, impossible
on escape. Return and Drain do have periodic tails, with c=1.
Return rules out a uniform period bound across its seeds.

## Formal scope

[ModFour.lean](ModFour.lean) works on exponent pairs. It checks the
residue of 3^i 5^j modulo four, both legs, the turn, the interior
condition for a positive stage, the endpoint updates and the
iterated time formulas. The model uses the endpoint at j=0 and
odd i≥3, exactly the range reached by these stages. At (1,0) its
default can differ from the integer table. The correspondence on
the indicated seeds, minimal moduli, least-time deductions and
limits are paper arguments.

## What the extra bit does

At modulus 270, all odd multiples of 135 select a single branch.
Modulo 540 they split in two. Even when both exponents exceed
their cutoffs the odd input can direct the transfer either way.
For example 135 and 405 take opposite directions. The parity of
the 3-exponent is preserved throughout each leg and switches at
the turn. Compare the single interior displacement in
[#100](https://github.com/AnarchoSystems/Collatz/issues/100).

The [doubling loop](https://github.com/AnarchoSystems/Collatz/pull/56)
uses explicit label primes and a scratch counter to double an
active count. Here the control is a residue of the data itself.
One long transfer and its reversal cost only linear time in the
current parameter even when they double it. Increment gives
stretched exponential escape, and Double has two distinct positive
extremal exponential rates.

The ordinary, mirror and +5 rules have varying odd-step ratio
(3+b/x)/2 for b=1,−1,5. None agrees on a whole infinite residue
class with a fixed transfer multiplier above. For instance at 135
their next values are 203, 202 and 205, all losing the factor 3,
whereas either return-leg multiplier adds powers of 3. These
computations give no orbit classification for the affine maps.
