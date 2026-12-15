# Charging a repeated correction once, even with moving defects

**Paper proof (PR #163), qualitative thresholds. No Lean certificate.**
How accurately can a few templates describe the parities of one orbit
when pieces may be inserted, deleted or changed at different places on
every use?

T halves even inputs and sends odd x to (3x+1)/2. Parity is read before
each step. Logs are binary and λ = log₂ 3. An *edit* replaces an interval
by an arbitrary binary string, and either side may be empty. Several edits
act on disjoint ordered intervals of the original word. Between two words
of equal length, cost is the total length removed, which equals the total
length inserted. Odd counts need not agree.

## Results

* **High floor (cycle scope).** Start at x ≤ 2^n and stay ≥ 2^(ηn) for 3n
  steps, with η > 0 fixed. Suppose b is fixed and n is large. If the second
  and third length-n parity blocks are each obtained from the first by at
  most b edits, their total cost exceeds 0.26n = (2/λ − 1 − o(1))n. This
  applies at a cycle minimum m with n = ceil(log₂ m) and η = 1/2 as m grows.
  If the max/min ratio over the window is 2^o(n), the total is ≥ (1−o(1))n.
* **No floor (escape scope).** Fix r, b ≥ 1 and B > 0. There are δ > 0 and
  K such that for all large n the following holds for every positive
  x ≤ 2^(Bn) whose first Kn states are distinct. The first K consecutive
  n-blocks cannot each be within ≤ b edits of total cost ≤ δn of one of
  r arbitrary length-n templates. The templates may depend on the orbit
  and on n. On escape this applies at every large n from a fixed start,
  and at any fixed later cut.

This goes beyond a fixed dictionary of exact tiles, because one edit
already produces unboundedly many distinct words. Sources (manuscripts,
not replayed here): the translated-monomial construction of rStation
paper 173 (Weaver, §§5–8), and the common-basis idea of rStation paper
276 (Lemma 3.3). The new feature is that a whole family of exchanges has
to work at once. A reappearing translated piece reuses one coordinate, so
its height is charged only once.

## 1. Charging distinct corrections

Fix B, C, η > 0 and J. Let L ≤ Cn and x ≤ 2^(Bn), with every state through
time L at least 2^(ηn). Split the L bits into at most J nonempty pieces of
any lengths. A piece w of length l and weight a satisfies
2^l T^l(y) = 3^a y + c(w) on its parity class (see
[ObservationCorrections](../Shared/ObservationCorrections.md)). For
c(w) ≠ 0 let R(w) be |c(w)| with all factors 2 and 3 removed. Let D be the
**set of distinct** values R(w) with c(w) ≠ 0. Then, uniformly,

    L ≤ log x − ord₃(x) log 3 + Σ_{R∈D} log R + o(n).            (1)

Here o(n) means εn for every ε > 0 once n is large in terms of the fixed
parameters. Since c(w) ≤ 3^l − 2^l, each distinct word costs at most λl.
At an occurrence from y to z,
c(w) = 2^l z (1 − ∏(1+1/(3u))^(−1)) ≤ 2^l l z/(3 min u), where the
product runs over the odd inputs u of the piece. So for a height ratio
2^o(n) the cost per distinct word is at most l + o(n).

**Proof sketch.** Suppose (1) fails by a fixed multiple of n along a
sequence, and pass to subsequences freely. Take S = {∞,2,3}. Let
M(t) = 2^t/3^(a(t)), where a(t) counts the odd inputs before t.
Telescoping gives

    Z = M(L) T^L(x) = x + Σ_j U_j,  U_j = M(t_j) c(w_j)/3^(wt w_j) = μ_j R_j,

with μ_j a positive S-unit of log height O(n). Stabilize the piece count,
the zero pattern and the equality pattern of the R_j. The product of the
actual step corrections gives

    Σ|U_j| ≤ x (exp(L/(3·2^(ηn))) − 1) ≤ x 2^(−ηn/2),            (2)

and ord₂ Z ≥ L. If no U_j occurs, then x = Z and (1) is immediate.

*Shifts.* Diagonalize over all rational polynomial zero tests, so the
sequences generate a domain. Modulo constant sequences the μ_j generate a
free abelian group of finite rank. Choose a basis γ, so μ_j = q_j γ^(a_j)
with q_j ∈ Q and integer vectors a_j. Small-sum estimate (paper 173, §5,
derived from the Subspace Theorem and S-unit finiteness): for distinct
exponents s and fixed rationals b_s, not all zero,

    |Σ b_s γ^s| ≥ 2^(−o(n)) max_{b_s≠0} |γ^s|.                     (3)

Take a large box I of shifts and a box E ⊇ I ∪ (I+a_j) with |E|/|I| close
to 1 (singletons in rank zero), and put m = |I|. Use the vectors
X_s = γ^s x and Z_s = γ^s Z for s ∈ I, together with shared coordinates
U_(R,e) = γ^e R for R ∈ D and e ∈ E. Let G be the set of pair labels. Then

    Z_s = X_s + Σ_j q_j U_(R_j, s+a_j).                               (4)

*Simultaneous exchange.* By (3) both X and Z are independent lists. Let d
be the dimension of span(X, G), which equals span(Z, G) by (4). Claim:
some H ⊆ G with |H| = d − m makes both (X,H) and (Z,H) bases. For any
partition G = A ⊔ B', the spans of (X,A) and (Z,B') share the vectors
W_s = X_s + Σ_{labels in A} q_j U. These W_s are independent: in any fixed
combination the X part is ≥ x 2^(−o(n)) times the top monomial by (3), and
the rest is O(x 2^(−ηn/2)) times it by (2). A label repeated at several
shifts lies on one side throughout. Hence
rank(A mod X) + rank(B' mod Z) ≥ d − m. Edmonds' matroid intersection
theorem, applied to the two quotient linear matroids on G, then gives H.

*Product over places.* Use the coordinate forms of (X,H) at ∞ and 3, and
those of (Z,H) at 2. By the product formula all shifts cancel, and the
product of local values is at most
(x 3^(−ord₃ x) 2^(−L))^m ∏_{R∈D} R^|E|. Each H coordinate pays its rough
part once. Since Σ log R = O(n), a suitable box turns the assumed linear
saving into an exponentially small product, in fixed dimension and at
height 2^O(n). The S-integer Subspace Theorem then gives a fixed rational
dependence infinitely often, which contradicts stabilization and the basis
property. In dimension one the two forms differ by a fixed rational factor
at 2, so the product is bounded below directly.

## 2. From pieces to edits

Suppose W consecutive blocks are covered by r templates, with edit cost
d_j in block j. Split each template into Q grid cells of length
≤ ceil(n/Q). Keep the cells untouched by edits. Counting partial end cells
of deletions and cells containing insertion points shows that the rest of
block j falls into boundedly many pieces of total length
≤ d_j + 2b ceil(n/Q). Lengths are equal, so the leftover output is n minus
the retained length. All intact cells together cost ≤ rn in distinct-word
length. Applying (1) and letting Q → ∞ gives

    Wn ≤ log x + λ(rn + Σ d_j) + o(n).                                (5)

For height ratio 2^o(n) the factor λ may be replaced by 1. With W = 3,
r = 1 and x ≤ 2^n this gives the high-floor statements.

## 3. Removing the floor

Put δ = 4^(−4b−6) and h = floor(δn). Call a block *low* if some input in
it is below 2^h, and fix one such date per low block. Group all low blocks
except the last by three data: the template labels of the block and its
successor, and the length-h bin of the chosen offset. There are at most
r² ceil(n/h) groups.

*Two low blocks in one group repeat a state.* Let p be the left edge of the
bin. Consider the 4b+1 disjoint intervals [p+t, p+3t) with t = 8h·4^i,
0 ≤ i ≤ 4b, which fit since 3t ≤ n. Mark each of the ≤ 4b edits by its
closed deleted interval, or by its insertion point. Gaps between the test
intervals exceed h, so each mark meets at most one of them, and some
interval is intact in both realizations. Its 2t-bit word occurs within 2h
of offset p+t in each realization. It starts at most t+2h steps after a
low date, so its starting value is < 2^(t+3h) < 2^(2t), since T at most
doubles. The two dates differ, because the block origins differ by ≥ n.
Equal 2t-bit parity words force congruence mod 2^(2t), and with the size
bound this gives equal states.

Under distinctness there are therefore at most P = 1 + r² ceil(2/δ) low
blocks. Choose W > max(B,2) + λ(r + Wδ) and K = (P+1)W + P. Then some run
of W consecutive blocks contains no low block. Start it at the beginning
of a maximal such run. Its starting value is ≤ 2^(max(B,2)n), and the
floor holds with η = δ/2. Now (5) contradicts the choice of W.

## Controls, scope and open inputs

* **Other translations.** For a fixed odd translation u, corrections are
  multiplied by u. Costs change by O(1) per piece, and (2) holds with
  exp(|u|L/(3·2^(ηn))) − 1. Signs are absorbed into q_j, and y+|u| grows
  by at most 3/2 per step in the low-block step. So the mirror and +5 pass
  every step, and the argument does not separate the classical map. Their
  small cycles repeat states, so the no-floor statement is vacuous on them.
* **Cycles vs escape.** The high-floor bound constrains parity
  self-similarity near a large cycle minimum. The no-floor bound applies
  to any distinct trajectory, including escape. Neither excludes a cycle or
  an escape: nothing forces orbit parities to stay near a small template
  collection.
* **Open inputs.** Verification of the small-sum estimate (3) as stated in
  the manuscript rStation 173, §5. [Local repeats](local-repeats.md)
  (#170) sketches a derivation from S-unit finiteness and the Subspace
  Theorem, which has not been checked. Any numerical onset for (1). The
  weakened form of (1) used downstream is in
  [DistinctCorrections](../Shared/DistinctCorrections.md). The
  thresholds are ineffective because of the Subspace Theorem.
* The submission reports modular checks of the partition inequalities and
  the common-basis searches, and exact checks of partial affine sums for
  translations 1, −1, 5 and 7. These were not reproduced here, and they
  test only algebra and sign conventions.
