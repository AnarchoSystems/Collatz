# One band of directed implications and a sparse universal family

**Paper argument (PR #194), conditional on manuscript inputs** (listed
below). No Lean. The replacement identities were checked here at v = 0
and v = 1. The submission reports a direct check for v < 100000, which
was not reproduced.

Logs are binary. T(2x) = x and T(2x+1) = 3x+2. Take a graph on the
positive integers with ordinary edges x ↔ T(x) and selected arrows

    A(s) = 81s + 2  →  B(s) = 729s + 20.                             (1)

An arrow stands for the implication "if the tail reaches 1 then so does
the head". Its truth is **not** assumed. Ordinary edges preserve
reaching 1 in both directions. So a directed path from a vertex that
reaches 1 to one that does not must contain a failed arrow, and the path
can be checked without knowing which vertices reach 1.

## Statement

There are absolute C > 1 and c > 0 with the following property. For
large M, use only arrows with M ≤ s ≤ M^C and 128 | s, and delete an
arbitrary set of at most V^(1/2) of them in each octave [V, 2V).

1. One strongly connected component contains every integer ≤ M^c.
2. In every octave [X, 2X) with X ≥ M, all but O(X M^(−c)) integers lie in
   that component, with paths to and from 1 of length O(log X + M^C)
   that use O(M^C) arrows.
3. Hence, outside O(XM^(−c)) parameters per octave, a failure at t forces
   a failure among O(M^C) surviving arrows of the band, and this list can
   be found by finite graph search. M may grow arbitrarily slowly with X.

Without the inverse-block input of §3, parts 2 and 3 still hold for
X ≥ 4M², with a common hub in place of 1.

**Universal family.** There is a computable set S of multiples of 128
with |S ∩ [1,X]| ≪ log² X such that, if any integer misses 1, infinitely
many arrows with ranks in S fail. If every integer reaches 1, no arrow
fails. So Collatz is equivalent to S containing only finitely many
failed arrows. This gives no efficient search and no bound on the first
failure.

## Inputs (open)

* Steering with one replacement per block: rStation papers 225 and 345
  (manuscripts). In l blocks reading ≤ Ll low bits, the fraction of
  words whose two arms fail to fuse is O(ρ^l) with ρ < 1.
* Two-resolution comparison and the fixed-clock inverse block (from
  Wren's joint-atom lower bound): rStation paper 348 (manuscript).
* The signed estimate of Younso §4.1 (8) (preprint), used only in §5.
  See also [resonant-landings](resonant-landings.md).
* A polynomial irrationality measure for log 3. The submission uses
  exponent 9/2, but any fixed polynomial bound suffices after adjusting
  constants.

## 1. Local paths

The replacement move w → 3w − 1, with w = 1 + 16384v and s = 128v, is
realized through

    T(A(s)) = T^8(w),   T^6(B(s)) = T^14(2w−1),   T(2w−1) = 3w−1.

Outside O(W^(1−a)) choices of r ∈ [W, 2W) and −3 ≤ j ≤ 2, steering with
l = floor(d log W) blocks gives paths of length O(log W) both ways
between r and 3r + j. The arrow ranks lie in [W^(1/2), W²]. For each
padded word, the site of a replacement is strictly increasing and
affine in the unread bits, so deletions spoil only
O((l+1) 2^(Ll) H^(1/2)) starts, with H ≤ W².

## 2. A common hub

On the circle, put r_W(x) = floor(W·2^x) and Sx = x + log 3 mod 1. Cells
connect across a doubling (W → 2W) and along rotation steps (x → Sx),
except on measure O(W^(−a)). Let P be the first power of two ≥ M², let
Z ≥ P^K with Ka > 12, and let Q be a convergent denominator of log 3 in
[P², P^O(1)]. By Markov's inequality, some x has all Q rotation edges
usable at scale Z and few bad lifts. The orbit points then cover all but
O(P^(1−a)) cells of [P, 2P), and these cells connect to the hub r_P(x).

## 3. Small starts

Take δ < min(a/4, 1/4). For n ≤ P^δ, pass along ordinary edges to a
unit u mod 3 with u ≪ n. The inverse block gives ≥ g^(j(1−δ)) preimages
z with T^(jl₀) z = u and |z − g^j u| ≤ H₀ g^j. These are doubled into
[P, 2P) and outnumber the uncovered cells, so n joins the hub in both
directions. This includes n = 1.

## 4. Transport up to exponential scale

For log X ≤ 2P^b, all but O(XP^(−b)) starts in [X, 2X) enter a covered
cell of [1, 2P) by time 20 log X. Proof: a record argument on 0.6i − A_i
gives T^i(x) = a_i x + O(1), with multiplicity O(1 + 1/a_i). A Hoeffding
bound on the next floor(U_i/2) bits advances the record by 0.08h. The
landing cell is a_i x(1 + O(i/P)), so landing outside the covered cells
costs O(X (log X)^3 P^(−a)). For M ≤ X < 2P use the inverse block again.

## 5. Removing the upper cutoff

Let F(t,k) be the failure probability by deadline k for an integer in
[2^t, 2^(t+1)). The signed estimate gives
F(t,k) = (F(t−1,k−1) + F(t−1+log 3, k−1))/2 + O_A(t^(−A)) for t > P^b.
Follow the walk with drift below −0.2 down to height P^b. Bounded strip
visits keep the summed error at O_A(d^(1−A)), and §4 finishes the proof.

## 6. The sparse family

Start with M = 4. At stage n, put P = M², Z = 2^(P^12), then replace M by
Z^4. Use no deletions, and let k = 1 + v₂(n). Search for a path from 1 to
k of length ≤ (log Z)^3, with ranks in [M, Z²] divisible by 128 and at
most h(1+i)² arrows of rank ≤ 2^i. Minimize h, then the length, then the
lexicographic vertex list. Add the ranks of the chosen path to S. By
§§1–3 the search eventually succeeds with bounded h. Each stage costs
O(log² Z) ranks, and these costs sum geometrically. Every target is
selected infinitely often and M → ∞, so a target that misses 1 forces
failures at unbounded ranks.

## Controls and what survives

* If a fixed u misses 1, every large band has some octave with more than
  √V failed arrows. The same holds for every nonconstant T-invariant
  binary colouring, since the paths are independent of the colouring.
* **Mirror and +5.** The identities use the +1 map: at v = 0, T(A(0)) = 1
  but T^8(1) = 2 for +5, and for the mirror T^6(20) = 7 but T^14(1) = 1.
  So the routing does not transfer directly. It still yields no
  separation, because no failed arrow is known.
* **Cycles and escape.** Neither is excluded. The parameter of the
  least failed arrow may itself be exceptional. Strong connectivity with
  extra arrows is not ordinary coalescence of orbits.
* **Ordinary joins.** [fast-join](fast-join.md) (#201) shows that, for
  arrows after a separated climb to multiplier C, early ordinary joins
  have relative frequency exp(−Θ((log C)²/log X)).
* **Linear rank.** [linear-directed-cover](linear-directed-cover.md)
  (#195) shows, by a finite mixed residue cover, that some arrow fails at
  s ≤ 2^600 N, where N is the least start missing 1.
* **Compare.** rStation 345 gets logarithmic path length with a power
  saving at fixed rank exponent. Here the trade is longer paths for an
  error depending only on the band.
