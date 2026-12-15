# First repeated parity blocks across rises and falls

**Paper theorem (PR #185), ineffective.** No Lean. The integer
certificate in §4 was reported by the submission (two agreeing
implementations) and has **not** been reproduced here.

T is the shortcut map on an escaping positive orbit x_i = T^i(x).
r(k) is the shortest prefix length containing two equal k-bit parity
blocks at distinct starts (overlap allowed).

## Statement

    limsup_{k→∞} r(k)/k ≥ 13/2.                                    (1)

So for every c < 11/2, at arbitrarily large k the first floor(ck)
starts all carry distinct k-bit words. Returns to very low log height
between the two occurrences are allowed. No limiting odd frequency is
assumed. The submission compares this with an unrestricted ratio
5.419… from PR #175, which is not in the reviewed context. Compare
[local-repeats](local-repeats.md) (#170) for repeats among clock
neighbours, and [unequal-islands](unequal-islands.md) (#187) for
approximate copies of uniformly low windows, which needs no small-sum
input.

**Mechanism.** One count of repeated positions is kept across returns.
The arithmetic estimate is applied only **inside** one excursion at a
time. This bounds each excursion's duration relative to its start,
which lowers the global growth slope. The step can then be iterated.

## 1. Scaled limits

Logs are binary, λ = log 3, β = λ − 1 and c = 2/11. Assume the limsup in
(1) is < 13/2. Then for each u > 0 and large n there is a repeat of length
floor(cun) whose second start is before un by a positive multiple of n.
Pass to a subsequence of n along which log(x_i)/n at time i/n converges
locally uniformly to h. Then h(0) = 0, h ≥ 0, and secant slopes lie in
[−1, β]. Take Hausdorff limits in each box [0,M]^3 of the scaled triples
(first start i, second start j, length l), including all shorter
matches. Each finite list of limit triples is realized simultaneously.

The two states agree in l parity bits, so they are congruent mod 2^l.
They are distinct by escape, hence

    l ≤ max(h(i), h(j)),                                            (2)
    max_{0≤v≤u} h(v) ≥ cu     for all u > 0.                         (3)

Let S(u) be the measure of the union of the open intervals (j, j+l)
below u. S is nondecreasing and 1-Lipschitz. At an unmarked u > 0 there
is a triple with l = cu and

    j ≤ (1−c)u,     S(j+cu) = S(j) + cu.                             (4)

## 2. Budget inside one excursion

For a component (s,z) of {h > 0} (possibly z = ∞),

    λ S(t) ≤ βt + s     (0 ≤ t ≤ z, t finite).                       (5)

**Proof.** For t ≤ s this is S(t) ≤ t. For s < t < z, approximate S(t)
from inside by finitely many intervals and realize them at scale n.
Truncate and trim to boundedly many disjoint targets with earlier
sources. For a tiny lag d, replace it by its least multiple v ≥ ρn,
which drops < ρn letters. Cut the targets into chunks of length ≤ v and
trace copies back, so each chunk's source ends before its target. This
tiles [0, floor(tn)) by boundedly many atoms and copies, with total
original length ≤ (t − S(t) + δ)n. Refine at a cut floor(vn), s < v < t,
and propagate the split through the copies. On [vn, tn] log heights have
a positive linear floor, so (8) of §5 gives
t − v ≤ h(v) + λ(t − S(t) + δ). Let δ → 0 and v ↓ s, and use h(s) = 0.
No estimate crosses a low cut.

## 3. Excursions start late and end early

**No excursion starts at 0.** Otherwise put a = inf_{0<t<z} S(t)/t. The
infimum can be approached at unmarked dates. At such u, (2) and (4) give
j ≥ cu/β and S(u) ≥ aj + cu, so a ≥ c/(1 − c/β) > 1/4. Then (5) at j+cu
would need cu ≤ (β − λ/4) j ≤ (β − λ/4)(1−c)u < cu, a contradiction. By
(3) some excursion exists, so it starts at some s > 0.

**Slope iteration.** Suppose h(v) ≤ dv globally, starting with
d = 117/200 > β. Rescale an excursion so that s = 1. Before 1,
h(v) ≤ min(dv, 1−v) ≤ d/(1+d). After 1, h(v) ≤ β(v−1). So in (4)

    j ≥ cu/d,     and  j ≥ 1 + cu/β  if cu > d/(1+d).                (6)

If (4)–(6) force z/s < L for every excursion, then

    h(v) ≤ d'v,     d' = (117/200)(L−1)/(L + 117/200),               (7)

since h(v) ≤ min((117/200)(v−s), Ls − v) on each excursion.

## 4. Integer certificate (reported, not reproduced)

Grid D = 500. b_i lower-bounds 11·D·S(i/D) on the rescaled excursion.
A fully marked cell adds 11. Otherwise an unmarked u in the cell gives
(4) with 11Dcu ≥ w = 2(i−1), so b_i ≤ b_m + w is admissible for
m = floor(Dj) passing (6), (4) and (5) at j+cu. Bounds use
15849/10000 < λ < 15850/10000 (2^15849 < 3^10000 < 2^15850). With d = P/Q:

    b[0] = 0; for i = 1..5000: w = 2(i−1); b[i] = b[i−1] + 11
      for m < i: skip if 11m > 9i; skip if 11P(m+1) ≤ Qw;
        skip if w(P+Q) > 11DP and 1287(m+1−D) ≤ 200w;
        skip if 15849 b[m] + 10000w > 64350(m+1) + 110000D;
        b[i] = min(b[i], b[m] + w)
      if 15849 b[i] > 64350 i + 110000 D: L = i/D,
        P = 117(i−D), Q = 200i + 117D, next round

The cell i = 1 may use u = 0. The reported failing indices for rounds
1–10 are 3691, 2892, 2572, 2382, 2247, 2142, 2041, 1938, 1816 and 1692.
The corresponding b are 18462, 15216, 13915, 13146, 12597, 12171, 11762,
11344, 10850 and 10345. Checked here: round 1 gives d' ≈ 0.4686 by (7),
and the final d = 139464/396900 matches i = 1692. Then d/(1+d) < 0.261, so
at any rescaled zero, max h on [0, 1.45] ≤ max(0.261, 0.585·0.45) = 0.26325,
which is < c·1.45 ≈ 0.2636. This contradicts (3) and proves (1).

## 5. Tile cost

The needed input is the window form of
[distinct corrections](../Shared/DistinctCorrections.md) (#163). Take a
window of length L = O(n) with log heights in [ηn, Cn], start x, and
boundedly many tiles. Then

    L ≤ log x + λ Σ_{distinct tiles w} length(w) + o(n).            (8)

A tile with 2^l y' = 3^a y + c(w) has 0 ≤ c(w) ≤ 3^l − 2^l. This bounds the
prime-to-6 part R by 3^l, so each distinct tile costs ≤ λ·length. The
submission re-derives (8) through these steps: Z = 2^L y_final/3^(odds)
equals x + Σ μ_j R_j with {2,3}-unit μ_j; a small-sum lower bound via
Evertse–Schlickewei–Schmidt and the p-adic Subspace Theorem; a common
basis from Edmonds matroid intersection; and the product formula at
∞, 2 and 3. This follows Weaver, rStation paper 173 (manuscript). The
small-sum step is the same open input flagged in
[translates-and-defects](translates-and-defects.md) and is not
independently verified here.

## Controls and open obligations

* **Mirror and +5.** Every step holds on high positive paths, with the
  corrections scaled by the translation. No map is separated.
* **Cycles.** A cycle repeats at bounded lag, so (1) is specific to
  escape and gives no cycle content. Escape is not excluded.
* **Open.** (i) Replay the §4 recurrence. (ii) The small-sum input of
  (8). (iii) Must r(k)/k be unbounded on escape without a growth
  hypothesis? (iv) The bound is ineffective in k.
