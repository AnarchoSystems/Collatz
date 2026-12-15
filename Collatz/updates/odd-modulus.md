# Can an odd modulus ever shorten a stopping time?

15 December 2026. Residue certificates are the cheapest tool in the tree:
`Core.sieve_mod` discharges a class `r` mod `2^k` as soon as `goodB k r`
finds a time `t ≤ k` with `3^(odds r t) < 2^t` and `run r t ≤ r`. A natural
hope is that a finer modulus sees more — classes modulo `3^j·2^k`, modulo a
primorial, or modulo the `b` of a translated map. This entry rules that out
for deadlines: the odd part of a modulus carries no information about descent
within a fixed horizon.

[OddModulus.lean](../OddModulus.lean) uses Std and `Collatz.Core` only.

## The refined affine law

`OddModulus.affine_le`: for `t ≤ k`,

    run (r + 2^k·j) t = run r t + 3^(odds r t) · 2^(k−t) · j.

`Core.affine` is the case `t = k`. The extra factor `2^(k−t)` is what makes
the statement usable at intermediate times, and it is the reason the
comparison `run n t < n` is decided by the sign of `3^(odds r t) − 2^t` once
the class parameter `j` is large: the increment on the left is
`3^(odds r t)·2^(k−t)·j` and on the right `2^k·j`.

## Heavy classes have no deadline

`heavy_no_descent`: if `2^t < 3^(odds r t)` for every `1 ≤ t ≤ k`, then every
`n = r + 2^k·j` with `j > r` satisfies `n ≤ run n t` for all `t ≤ k`.
`heavy_not_good` is the matching statement about the sieve test: such an `r`
is not `Good k`. `ones_odds` and `ones_heavy` show the hypothesis is met by
`r = 2^k − 1` at every horizon, via `Core.climb`.

Two readings. First, the property "this class descends within `k` steps for
all large members" is a function of `r mod 2^k` and of nothing else, so a
certificate at horizon `k` can extract exactly `k` binary digits of
information and no more. Second, heaviness is a condition on the parity word
alone; `Mirror.lean` has the same affine law with the same exponents, so the
criterion cannot distinguish `3x+1` from `3x−1`, and must not: both have long
rises.

## Odd moduli

`rise_witness` is the construction. For odd `M`, the inverse of `2` modulo `M`
is `(M+1)/2`, and `pow_unit` turns that into `2^K·((M+1)/2)^K = 1 + M·W` with
the single induction `succ_pow`: `(M+1)^K = 1 + M·W`. Taking

    m = (r+1)·((M+1)/2)^K + M·(L+2),    n = 2^K·m − 1

gives `n ≡ r (mod M)` by construction, `n > L`, and `m ≥ 2`, so `Core.rising`
applies and `n ≤ run n t` for all `t ≤ K`.

* `rise_class`: every residue class modulo an odd `M` contains arbitrarily
  large starts with no descent within `k` steps, for every `k`.
* `rise_class_two_part`: the same `n` can be forced to satisfy
  `n ≡ −1 (mod 2^s)` as well, by using scale `K = k+s`. With the Chinese
  remainder theorem this pins a full class modulo `2^s·M`.

So for every modulus `M = 2^s·M₀` with `M₀` odd and every horizon `k`, the
class of `−1` modulo `2^s` together with any residue modulo `M₀` contains
arbitrarily large starts that do not descend within `k` steps. Enlarging `M₀`
never shortens the guaranteed stopping time of a class. Only the two-part can,
and at horizon `k` it is already exhausted by `goodB k`.

**What this does not say.** It does not say that classes which are not `−1`
modulo `2^s` descend quickly: `110` repeated is a heavy word that is not all
ones, so long rises occur in many classes, and `heavy_no_descent` covers them
all. It says nothing about odd moduli used for other purposes — the `3^k`
sieve in verification work (Barina) removes candidate starts by a different
mechanism, not by a descent deadline, and nothing here bears on it. It also
says nothing about ancestor steering, where odd moduli do matter: compare
`Invariants.class_run` and the `uniform_time` row on
[basin classes](../QUEUE.md#d1-a-basin-that-hits-every-progression-yet-avoids-every-scaled-trap),
where a progression is a target rather than a certificate.

**Controls.** For `3x−1` replace `2^K·m − 1` by `2^K·m + 1`: the mirror climbs
on `x ≡ 1 (mod 2^K)` exactly as the ordinary map climbs on `x ≡ −1`, with the
same affine law and the same count of odd steps, so every statement above
holds verbatim with the sign flipped. For `(3x+b)/2` the climbing family is
`x = 2^K·m − b`, which maps to `3·2^(K−1)·m − b`, so the same construction
runs for every positive odd `b`, in particular for `3x+5`. No step of this entry uses the sign, which is why it can only ever be a
barrier and never a tool.

**Position in the literature.** The parity-vector bijection (Terras 1976,
Everett 1977) and long rises at `2^k − 1` are classical, and the
[least](../../obstructions/least/) row records "no uniform deadline" from
them. The only additions here are the uniformity over *every* residue class of
*every* odd modulus, which needs the unit construction rather than a single
family, and `affine_le`, which is the intermediate-time affine law that the
tree so far states only at `t = k`.

## Question

Is there a certificate class whose decision depends on more than `r mod 2^k`
at horizon `k` and that is still finitely checkable? Every test in this tree
reduces to a word condition plus one comparison with the representative. A
certificate mixing the height history with the word — for example a condition
on `⌊log₂ n⌋` relative to `odds n t`, as in
[observations](../../obstructions/observations/OBSERVATIONS.md) — escapes the
argument above, because it is not a congruence condition at all.
