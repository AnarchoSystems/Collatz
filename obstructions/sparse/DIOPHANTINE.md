# Two powers, one orbit

Research note for [Diophantine.lean](Diophantine.lean).
The reusable ABC predicate and powers lemma are in [ABC.lean](../../Collatz/ABC.lean).
The Collatz conjecture remains open in this project.

## What the December manuscripts suggest

The [December 12 release](https://github.com/openai/math/blob/main/history.md#december-12-2026)
includes [Schanuel](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf),
[its p-adic counterpart](https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf),
[abc](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)
and [effective Vojta](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf).
Their verification status varies according to the
[repository overview](https://github.com/openai/math). This project has
not verified any of those manuscripts.

A long parity agreement is a quantitative approximation problem.
Algebraic independence of logarithms alone supplies no bound on
the precision of an individual approximation. Vojta's Theorem A has
a proper exceptional set that would have to be handled in any
higher-dimensional application. The three-term case already occurs
in this problem, so we isolate the precise input from abc.

## Where the equation comes from

Use the shortcut maps, halving immediately after an odd operation.
If there is any positive counterexample, take the least one n. Write
n+1 = 2^a m with m odd. After a consecutive odd steps the value is
3^a m−1. By `Exit.Least.single` exactly one halving follows. Write
z for its result and z+1 = 2^b u with u odd. Then

    3^a m + 1 = 2^(b+1) u.

`first_two` proves this and identifies both stretches of the orbit.
The argument applies whether the counterexample cycles or escapes.

## Unconditional mirror experiment

Let z = (3^(a+d) m − 1)/2, the positive value after a+d odd steps
and a halving. On the minus side start at 2^d v + 1 and take d odd
steps and one halving to arrive at s = (3^d v + 1)/2, for odd v.
For arbitrary positive s satisfying this equation, `transfer` gives

    first t parity bits agree  ↔  2^(t+1) divides 3^a m + v.

Indeed, the sum of the current values is even exactly when the bits
agree. Its next value is half or three halves of that sum. This proves
`match_iff`. Substitution cancels the odd factor 3^d.

The cycles through 5 and 17 give (d,v,s) = (2,1,5) and (4,1,41).
Align the two positive starts by using the same a and m. The entire
length of agreement is identical in both experiments (`same_length`).
For example, a = 1 and m = 5 give 3m+1 = 16. The starts 39 and 159
reach 67 and 607 after their respective rises and one halving. They
agree with 5 and 41 respectively for exactly three parity bits.

* `short` rules out two matched steps for either probe if m is a power
  of three, including 1.
* `rare` fixes m and the probe. Any two excess lengths a admitting
  at least t+1 matched bits differ by a multiple of 2^t. This follows
  by cancellation and the order of 3 modulo powers of 2.
* `both` fixes a and t instead. Some odd m below 2^(t+1) realizes
  both matches. Thus arbitrarily long agreements really occur in the
  positive integers when m is allowed to vary.

## Conditional bound

For q ≥ 1, use abc with epsilon 1/q. The Lean predicate `ABC q B`
asks for (a+b)^q ≤ B R^(q+1) for coprime positive a,b whenever
a b (a+b) divides a power of a **positive** R. Such an R contains all
prime factors.

**Audit fix (Claude, 2026-12-13).** Until this date the predicate omitted
0<R. Then R=0, k=1 satisfies the divisibility and the conclusion fails,
so `ABC q B` was refutable for every q and B (`ABC.zero_case` checks the
old form) and every theorem taking it as input was vacuous. With 0<R
added all dependent proofs still check unchanged except for supplying
positivity; `Grouping.radical` now takes 0<R explicitly.

**External Lean discharge (Claude, 2026-12-13).**
[optional/oai-abc/Bridge.lean](../../optional/oai-abc/Bridge.lean) proves
`collatz_abc_all : ∀ q, ∃ B, Collatz.Diophantine.ABC q B` from
`OAI.NumberTheory.ABC.Effective.explicit_abc_bound` (openai/math commit
0a7d702, Lean v4.34.1, Mathlib d13f23b), with B = cutoff(1/q)^q and
rad(abc) ≤ R. `#print axioms` shows only propext, Classical.choice and
Quot.sound, for the bridge and for `explicit_abc_bound` itself; the 569
imported OAI files contain no sorry, axiom, extern or kernel-skipping
option. Run `bash scripts/check-oai-abc.sh`. The manuscript is
unrefereed, but its Lean proof is kernel-checked. Because the toolchains
differ, the main build still lists ABC as a hypothesis. The same check
also proves `higher_abc_int`, the integer form of the release's sharp
higher abc (n+1 terms, exponent 1+ε, off a hypersurface P(n,ε)).
Theorem A of the abc manuscript would supply B by raising its
threshold to the qth power. This hypothesis remains explicit.

Write 3^a m + v = 2^(t+1) u. After cancelling the gcd g of 3^a m and v,
one can use R = 6m(v/g)u. Restoring g and cancelling u gives

    2^((t+1)(q+1)) ≤ B (6mv)^(q+1) (3^a m + v).

See `powers`, `compression` and `shadow_bound`. For fixed m and v,
if the hypothesis holds for every q with its own B, then t/a tends to
zero as a tends to infinity. First fix q, take logarithms, then let
q grow. The same calculation controls the second rise in `second_rise`.

`limit` handles an expanding block of p steps with affine map
2^p T(x) = (2^p + L)x + C, L > 0. If repeated r times from z, then
2^(pr) divides Lz+C. With 2z+1 = 3^a m, we have

    2^(pr+1) divides 3^a m L + (2C−L).

The offset satisfies C ≥ L, so the added term is positive. For the
minus map the corresponding quantity is Lz−C. On the three-step
cycle at 5, L = 1 and C = 5, giving zero exactly. `mirror_breaks`
checks that no finite bound of the displayed plus form works on these
mirror repetitions. A divergent mirror orbit need not have this zero.

## What is missing

The least counterexample argument supplies an equation. It supplies
no reason for a long second rise, small cofactors, or a long repeated
expanding block. A general cycle could also have a contracting whole
period. The height bound alone therefore gives no contradiction, even
granting the manuscript. The question worth testing next is whether
minimality forces a collection of simultaneous approximations whose
combined precision beats their height cost.
