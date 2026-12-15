# Parity matches with unequal odd counts on changed intervals

**Paper proof (PR #187)** using Evertse's Corollary 1. It needs no
high-state floor and no small-sum input from
[DistinctCorrections](../Shared/DistinctCorrections.md). No Lean. I
checked the proof outline here. The submission's finite checks (starts
1..20, length 7, q = 1, −1, 5) were not reproduced.

Logs are binary, λ = log 3 and β = λ − 1. T_q sends even z to z/2 and odd z
to (3z+q)/2, for a fixed odd q. Fix S ∋ 2, 3, and let R(z) be |z| with the
primes of S removed.

## Path inequality

Let x, y be T_q-paths of length L with |x₀|, |y₀| ≤ 2^(BL), d_t = x_t − y_t
and d_L ≠ 0. Cover the parity mismatches by at most r disjoint intervals
[s,e), each containing a mismatch. On an interval let a and b be the odd
counts and C_x, C_y the corrections. Choose k ∈ {a, b} independently on
each interval, and put

    F = 2^(e−s) d_e − 3^k d_s = C_x − C_y + (3^a − 3^b)·(y_s if k=a, x_s if k=b).

For fixed B and r, uniformly as L → ∞,

    L ≤ v₂(d₀) + log R(d₀) + Σ log R(F) + o(L).                      (1)

With single-bit mismatches, each costs min(log R(2x_t+q), log R(2y_t+q)).
For a = b the state term vanishes, even on an interval of width
proportional to L. Example: if d₀ is odd with R(d₀) = 2^(o(L)), log heights
are O(L) and there are 1..r mismatches, then at some mismatch both shifted
states have R ≥ 2^((1/r − o(1))L).

**Proof.** Outside the intervals the difference evolves by common single
steps with zero correction. Summing gives X + Σ U = Z with X = 3^A d₀,
U = 2^s 3^(A−A_e) F and Z = 2^L d_L. If the first mismatch in [s,e) is at t,
then v₂(d_s) = t − s, so v₂(U) = t < L. The entries other than X have
pairwise distinct 2-adic orders, so no proper subsum vanishes. (With no
mismatch, 2^L | d₀.) Divide by the gcd g and apply Evertse (see
[SUnitSeparation](../Shared/SUnitSeparation.md)), using
R(Z/g) ≤ H·2^(v₂(g)−L), v₂(g) ≤ v₂(d₀), R(X/g) ≤ R(d₀) and
R(U/g) ≤ R(F). Since log H = O(L), letting ε → 0 gives (1). This follows
the rough-part argument of rStation 276, Remark 4.1 (manuscript). The
synchronized case there (equal counts) has stronger uniformity.

## Escape consequence

On a positive escaping orbit, suppose that along L → ∞ a window of L steps
from date i has all log heights o(L). Suppose another window from date j
differs from it only inside boundedly many intervals of total width o(L),
with no condition on the odd counts. Then

    j > i  ⇒  j − i ≥ (1 + 1/β)L − o(L),    j < i  ⇒  i − j ≥ 2L − o(L).

So for fixed 0 < a < 1 + 1/β = 2.7095…, the Hamming distance from a low
window to every window starting 1..floor(aL) dates later tends to
infinity. No global odd frequency is assumed.

**Proof.** Only offsets O(L) matter, so both starts have log size O(L).
Let x be the low window, and choose k = b throughout. Each F has log size
o(L), because x_s is small, the corrections are ≤ |q|(3^w − 2^w) and the
total width is o(L). Distinct escape states do not coalesce, so (1) gives
log y₀ ≥ L − o(L). Matching parities give log increments that agree up to
o(L) in total, so the y-window stays at height ≥ L − o(L). The windows are
disjoint. Going forward from x to y climbs at slope ≤ β + o(1); going
backward from y to x falls at slope ≤ 1 + o(1).

## Relations, controls and open questions

* Compare [two-place-echoes](two-place-echoes.md) (global density
  hypothesis), [local-repeats](local-repeats.md) and
  [excursion-repeats](excursion-repeats.md) (both use the #163 input).
  [robust-repeat](robust-repeat.md) (#186) separates early windows of
  an escape after boundedly many deleted runs, using (D).
* **Cycles.** The arithmetic applies to different phases of a least
  cycle, and the window argument applies as the minimum tends to
  infinity.
* **Mirror and +5.** Both obey the same bounds. No sign discrimination.
* **Open.** Nothing here forces low windows on an escape, or forces
  approximate copies of them. Uniformity in unbounded B or r is not
  claimed. The onset is ineffective.
