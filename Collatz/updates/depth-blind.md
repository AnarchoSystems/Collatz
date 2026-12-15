# What can a certificate that reads `k` steps of residues ever decide?

15 December 2026. The cheapest evidence in this tree is depth-`k` residue data:
the parity word, the affine coefficients and the states modulo `2^(k−i)` for
`i ≤ k`. `Core.goodB`, `Maximal.necessary`, the window tests and every
"check the first `k` steps" criterion read nothing else. This entry states the
uniform limit of that kind of evidence and proves it from theorems already in
the tree.

[DepthBlind.lean](../DepthBlind.lean) uses Std, `Collatz.Imitate` and
`Collatz.Pump`.

## The statement

`DepthBlind.blind`: for every horizon `k` and every cutoff `L` there is an odd
`b ≡ 1 (mod 2^k)` such that

* `T_b` has a primitive cycle through some `x > L`, with `x ≤ runB b x j` for
  every `j` and `gcd(x, b) = 1` (`Pump.two_insertions`), and
* for every start `y` and every `i ≤ k`,
  `runB b y i % 2^(k−i) = run y i % 2^(k−i)`, and the parities agree for
  `i < k` (`Imitate.run_mod`, `Imitate.parity_mod`).

`runB_one` identifies `T_1` with `Core.step`, via `Family.at_one`.

`no_depth_certificate` is the screening form. For any predicate `P` of the
truncated data `i ↦ orbit at min i k modulo 2^(k − min i k)`: if `P` holds for
the ordinary map, then `P` holds for a map that has a primitive cycle with all
values above `L`. The quantifier over `P` is what makes this a theorem instead
of a slogan — no shape of certificate is excluded by hand.

## What it does and does not refute

It does **not** say that a depth-`k` criterion is useless. `Core.sieve_mod` is
a depth-`k` criterion and it is sound: it discharges classes, which is real
work. The ordinary map may well have no cycles while `T_b` has them.

What it refutes is a proof of the shape

> `P` holds of the first `k` steps, and any map whose first `k` steps satisfy
> `P` has no nontrivial cycle above `L`.

The second clause is false for every `k` and `L`, because `T_b` satisfies `P`
and has such a cycle. So an argument that excludes cycles must contain at least
one step that fails for `T_b`, and locating that step is mandatory. This is the
adversarial methodology of this repository stated as a theorem, with the
adversary produced uniformly rather than chosen by hand, and with `b ≡ 1` mod a
prescribed power of two so that no finite amount of residue data separates the
adversary from the ordinary map.

## Which inputs are blind

The following tools are insensitive to `b`, so none of them can carry the
distinguishing step. Each is stated here for the ordinary map but holds for
`(3x+b)/2` with `x+b` in place of `x+1`, or with the same exponents:

| Input | Why it is blind |
| --- | --- |
| Parity word and odd counts at depth `k` | `Imitate.run_mod` for `b ≡ 1 (mod 2^k)` |
| Affine coefficients `3^a`, `2^t` and the correction `C(w)` | the return equation `2^t·y = 3^a·x + b·C(w)` is homogeneous in `b` |
| Growth of the shifted state | the odd step multiplies `x+b` by exactly `3/2` for every `b` |
| Density and weight counts (`Core.density`, `Core.sparse`) | proved verbatim for the mirror in `Mirror.lean` |
| Lower bounds for `\|2^t − 3^a\|` | a statement about powers only |

The inputs that are **not** blind, and therefore the only possible sites of a
cycle proof, are:

* the direction `3^a < 2^t` on a lap (`Core.cycle_ratio`), which fails on the
  mirror laps through 5 and 17;
* the divisibility `(2^t − 3^a) ∣ b·C(w)` with `b = 1`, where `Invariants.unit_denominator`
  gives `D = 1` only for `4 − 3`;
* primitivity and the class of `x` in `ℤ/b`, vacuous at `b = 1`
  ([basin classes](../QUEUE.md#d1-a-basin-that-hits-every-progression-yet-avoids-every-scaled-trap));
* positivity, through a verified range: `Core.no_short_cycles` uses
  `descentOK` at `2^16`, and the adversary here has its cycle above any `L`,
  so a verified range alone never closes the gap either.

## Position in the literature

Both ingredients are the repository's own: `Pump.two_insertions` is recorded as
"not found" in [LITERATURE.md](../../obstructions/LITERATURE.md), and the
residue-copying `Imitate.run_mod` is folklore (Terras, Everett). Lagarias 1990
already shows every periodic parity word comes from exactly one rational, which
is the same phenomenon in different coordinates. The contribution here is only
the combination and the quantifier over certificates. It is a barrier, not a
result, and it has no cycle or escape content of its own.

## Question

Is there a certificate at depth `k` that reads `b` as well — a joint condition
on the orbit data and on the translation — which is checkable at `b = 1` and
fails for the adversaries of `Pump`? `Invariants.unit_denominator` is one such
condition, and `Maximal.necessary` is another that separates `3x+47` while the
mirror still passes. A systematic search for conditions in this class seems
more promising than further depth-`k` tests, because the theorem above shows
the latter can never separate on their own.
