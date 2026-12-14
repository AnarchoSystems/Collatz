# Two parity blocks force a collision at bounded depth

**Paper theorem.** Fix odd integers a≥3 and b, and a positive
integer B. On signed integers let T halve even inputs and send
odd y to (ay+b)/2. Read parity before each step. There are
effectively computable K and n₀, depending only on a,b,B, with
the following property. For n≥n₀ and |x|≤2^(Bn), write

    X_j = T^(jn)(x).

If the first K consecutive, nonoverlapping parity blocks of
length n use at most two distinct words, two of X₀,…,X_K
coincide. The two words may vary with n and x. Their weights
are unrestricted. There is no assumption on drift, positivity,
substitution structure or the order of the blocks.

The proof below uses a published p-adic logarithm estimate in
one step. An elementary version for a small fixed relative
weight gap is given separately. Neither version is checked in
Lean. The constants from the proof are unsuitable for numerical
search. The conclusion concerns **aligned** blocks and gives
no upper bound on the number of such blocks needed by an escape.

## Coding two affine maps by one power series

Choose c a positive integer with 2^c≥a+|b|+4. Each step sends
|y|+1 to at most 2^c(|y|+1). For two distinct possible blocks,
labelled 0,1 in any order, put D=2^n and write

    D X_(j+1) = A_i X_j + C_i      when the label w_j=i.

Here A_i is a raised to the number of ones. Both A_i and |C_i|
are ≤2^(cn) by composing the branches. In fact at step t the
numerator correction stays fixed on a zero and becomes aC+b·2^t
on a one. If only one block occurs, add any distinct second word.

Each parity word of length n corresponds to one residue modulo D
and different words have different residues. Induct from the empty
word. Two lifts of the same residue to the next modulus give
opposite next parities since the composed numerator slope is odd.
In particular the residues −C_i/A_i modulo D are distinct.

Put

    Y_j = (A₀−D) X_j + C₀,       E = (A₀−D) C₁ − (A₁−D) C₀.
    z = D/A₀,       h = A₀/A₁ = a^u,       R = −A₀ Y₀/E.

The residue observation gives D ∤ E, so E≠0 and 0≤v₂(E)<n.
Direct subtraction gives D Y_(j+1)=A_i Y_j+iE. For any infinite
extension w of the labels define the formal series

    F_w(Z,H) = Σ_(j≥0) w_j H^(w₀+…+w_j) Z^j.

If t labels match, successive substitution yields

    R = Σ_(j<t) w_j h^(w₀+…+w_j) z^j
        − (A₀ Y_t/E) z^t h^(w₀+…+w_(t−1)).

Since v₂(z)=n and h is a 2-adic unit, the series converges
2-adically at z,h and

    v₂(R−F_w(z,h)) ≥ tn−v₂(E) > (t−1)n.                          (1)

Thus R is 2-adically integral for t≥1. The ordinary multiplicative
height of a rational in lowest terms is the larger of the absolute
numerator and denominator. From the displayed formulas z,h have
height ≤2^(cn) and R has height ≤2^((2c+B+1)n).

## Nonperiodic labels supply finite certificates

Suppose w is not ultimately periodic. Then F_w is transcendental
over Q(H,Z). The same holds over Q(Z) after fixing H to any
positive rational. Here is a proof in both cases. Let the coefficient
field be Q(H) or Q respectively. If the series were algebraic, all
its derivatives would lie in the same finite extension of the
rational function field in Z, by implicit differentiation of its
separable minimal polynomial. Linear dependence and clearing
denominators would give a nonzero polynomial differential operator
annihilating it.

Writing f_j for the coefficients and comparing powers would give

    Σ_(i=0)^s p_i(j) f_(j+i) = 0

for all large j, with polynomial p_i not all zero. Indeed each
operator monomial Z^v times derivative order l contributes shift
l−v with a polynomial of degree l in the index. Within any one
shift these degrees are distinct. Reindex to make shifts nonnegative.
Divide the equation by H raised to the number of ones before j.
The resulting normalized vector depends only on the next s+1
bits. On each window occurring infinitely often the polynomial
identity therefore holds identically in j. All sufficiently late
windows are of this kind. Take a coefficient of a power of j
giving a nonzero constant vector, and let i be its last nonzero
index. Given the first i bits of the window, the next bit is
forced since its normalized entry is either zero or a known
nonzero power of H. This finite deterministic rule gives ultimate
periodicity, also when i=0. This contradiction proves the claim.

Set L=4c+B+3. Choose d large and M=Ld. Seek a nonzero polynomial
P(Z,H,W) with integer coefficients of degree ≤d in each variable
such that P(Z,H,F_w(Z,H)) vanishes through degree M−1 in Z.
For power j, the coefficient has H-degree at most j+2d. Indeed
a product of l series coefficients at indices summing to at most
j contributes at most j+l to that degree. So there are at most
M(M+2d+1) linear equations over Q on (d+1)³ unknowns. Choose d
so the latter is larger, solve and clear denominators.
Transcendence gives a **finite** first nonzero term

    P(Z,H,F_w(Z,H)) = Z^m G(H) + higher terms,   m≥M.               (2)

The coefficients are integral polynomials. For each of the
finitely many h=a^u with integer u and G(h)=0, repeat the
construction with h fixed. These exceptional h are computable
by rational root testing, removing powers of H first. Only M
equations on (d+1)² unknowns are now needed for a polynomial
in Z,W, and d above suffices. Clear rational denominators of the
polynomial. This time the leading coefficient is a nonzero
rational with odd denominator, and all later coefficients also
have odd denominators because h is a power of an odd integer.
Use the corresponding m in each case.


For explicit size control put U=(M+1)^d. Each matrix entry has
absolute value ≤U, by counting tuples of at most d indices
between 0 and M−1 in a product of series. If the rank is r,
take r independent rows, r independent columns on those rows,
and one extra column. Signed maximal minors give a nonzero
kernel vector by determinant expansion, extended by zeros.
Thus the coefficient norm of P is ≤(r+1)! U^r. At rank zero
use a coordinate vector. The coefficient norm of G is at most
that of P times (m+1)^d and its degree is ≤m+2d. For fixed
h=p/q in lowest terms, clear the matrix by q^(M+d) since total
exponents from the series products are ≤M+d. The same minor
bound works with U multiplied by max(p,q)^(M+d).

### Specialization away from exact roots

For a fixed nonzero integer polynomial G and |u|≤n with G(a^u)≠0,

    v₂(G(a^u)) ≤ C_G,a log(2+n).                                   (3)

To justify this one external input, factor G over the algebraic
numbers in a fixed algebraic closure of Q₂ with v₂(2)=1.
A root α of valuation different from zero contributes at most
zero to v₂(a^u−α), including α=0. For a unit root apply
[Yu's p-adic logarithm bound](https://doi.org/10.1515/FORUM.2007.009)
in the form of [Bugeaud, Theorem G, p. 6](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=6)
to a^u α^(−1)−1. It is nonzero. The field, heights and prime
are fixed, and the maximum exponent is at most n. Treat |u|≤1
directly. Summing with multiplicities and including the leading
constant proves (3) effectively. In a fixed-h exceptional case
the replacement leading coefficient has constant valuation.

### Exact valuation contradicts height

For n large enough each relevant leading valuation is less than
n. Since the terms after the first have valuation at least
(m+1)n, evaluation at z,h has valuation exactly mn plus the
leading valuation. If t≥m+2 labels match, (1) shows that
replacing the series by R changes the result by a quantity of
valuation greater than (m+1)n. This uses integrality of all
arguments at 2 and polynomial factorization of a difference.
In particular P(z,h,R) is **nonzero** with valuation at least
mn, using the appropriate polynomial also at exceptional h.

On the other hand, clearing the three input denominators each
to power d gives a nonzero integer of absolute value at most

    (sum of absolute coefficients of P) · 2^((4c+B+1)dn).

The integer is divisible by 2^(mn), impossible for large n by
m≥Ld. The bound also works for the two-variable replacements.
Only the prefix through index m was used to certify (2), and
t=m+2 suffices for (1). Take the maximum t and size threshold
over the generic and exceptional cases for this w.

**Elementary variant.** If the weight difference |u| is small,
one can omit (3). For G(a^u)≠0 its valuation is bounded above
by log₂ of the coefficient norm (sum of absolute values) plus
deg(G) |u| log₂ a, by clearing an odd denominator. After the
finite selection below, choose ε>0 making the second term ≤n/2
for every selected G when |u|≤εn. This gives the theorem under
that extra weight restriction with no logarithm theorem.

## One effective bound for all label words

For an ultimately periodic label sequence there are indices i<j
with identical infinite tails. Take equal runs beginning there
of length l≥B+cj+3 **blocks**. The states X_i,X_j agree modulo
2^(ln) by the parity residue argument. By the step bound their
absolute difference is at most 2^((B+cj)n+2), strictly smaller
than the modulus. Thus X_i=X_j. This certificate depends on just
the first j+l labels, even if the remaining labels change.

Every infinite binary string now has a finite prefix which either
forces equality this way or supplies (2) and all of its finitely
many fixed-h replacements, including at least m+2 letters for
each order used. In the latter case the entire prefix is impossible
for sufficiently large n. No extension changes the leading terms.

Here is an effective selection. At each depth t examine every
binary word of that length. Check for the equal runs above. Also,
once t≥M+2, compute a kernel polynomial from the first M labels
by a fixed deterministic elimination rule. Seek a first nonzero
coefficient through index t−2. If found, compute its exceptional
powers and run the fixed-h tests with the same cutoff, again
choosing the polynomials from the first M bits alone. Mark a
word covered if either certificate succeeds or an ancestor was
covered. Stop when every word at that depth is covered. Otherwise
the uncovered tree would have paths of arbitrary length, hence
an infinite path by repeatedly choosing a child with unbounded
depth. This contradicts the preceding dichotomy.

Take K equal to the stopping depth and n₀ large enough for the
finitely many valuation and height comparisons. In the elementary
version use the same search, choose ε from the selected degrees,
then set n₀. The search itself involves neither n nor ε. This
proves the paper theorem.

## Substitution consequences

Let σ be a substitution directly on {0,1} with both images of
length q≥2, and w a one-sided fixed word which is not ultimately
periodic. For positive x and shift s≥0 the length of agreement
between the parity sequence from x and w starting at position s
is at most

    O(1+s+log₂ x),   improved to O(1+log₂ x) for primitive σ.

The constants are effective for each fixed map and substitution.
The bounds hold even with signed intermediate states. The two
images are distinct since otherwise w is periodic. Cutting at
equal lengths shows σ and its powers are injective. For a level
m tile of length n=q^m the difference in weights between the two
images is (d₁−d₀)^m where d_i counts ones in σ(i), by counting
at each substitution. Its absolute value is o(n), since opposite
constant images would force a constant fixed word or preclude
a fixed word. Thus even the elementary version suffices.

Use B=c+2. Skipping at most n bits from x≤2^n gives an input
of absolute value ≤2^(Bn). Take n the first power of q at least
n₀ and log₂ x, large enough for the weight condition, and in
the general case require n>s. In this case skip n−s bits to
tile 1. Find J>K+1 such that each pair of tails at distinct
indices 1 through K+1 differs at corresponding positions before
index J in both tails. Search terminates by nonperiodicity and
prefixes are computable by iterating the first letter. A match
through Jn bits of the unshifted word forces a boundary equality
among these K+1 tiles. But equal states give identical futures,
contradicting the differing tiles guaranteed by injectivity.
This bounds the match by Jn−s.

In the primitive case skip to the first tile boundary at or
after s. A match of K whole tiles there makes the parity
sequence periodic from at latest the end of those tiles with
period ≤Kn. To contradict this with bounded extra length,
choose v so every σ^v image contains all legal adjacent letter
pairs. Such a v exists because the initial letter generates
a prefix containing all pairs and some common power puts that
letter in every image. To find the pairs, close the internal
image pairs under taking the boundary pair of the images of a
known pair. All letters occur, and induction on iterates of the
initial letter proves completeness. Choose u with q^u≥K.
Every factor of length Kn lies in two adjacent level-(m+u)
tiles. Consequently every interval of length 2n q^(u+v)
contains all such factors since it contains a whole level-
(m+u+v) tile. There are more than Kn factors of length Kn.
Otherwise at some length below Kn the number of factors would
not increase on extension by one letter, starting from one
empty word. Unique right extension would imply ultimate
periodicity by finite determinism. A periodic segment of period
≤Kn cannot contain them all. This bounds the match by
(1+K+2q^(u+v))n. In both cases consecutive available scales
have ratio q, proving the rates.

For example 0→011 and 1→101 starting at 0 has frequency 2/3.
Its output obeys w_(3j)=w_j and w_(3j+2)=1, so any eventual
period can first be stripped of factors of 3 then forces an
eventually constant word, impossible since every tile has both
bits. For a=11 the drift (2/3) log₂ 11−1 exceeds one. This
example is outside the two-letter range of [#80](https://github.com/AnarchoSystems/Collatz/pull/80),
which also treats larger coded alphabets under a drift condition.
[#77](https://github.com/AnarchoSystems/Collatz/pull/77) treats
a=3 by a different elementary method. The explicit five-block
tests in [#75](https://github.com/AnarchoSystems/Collatz/pull/75)
and [#78](https://github.com/AnarchoSystems/Collatz/issues/78)
retain their interest at concrete depths.

## Controls and limitations

* On escape at least three distinct aligned blocks must occur
  among the first K at each eligible scale. The
  [rotations obstruction](../obstructions/rotations/) explains
  the limitation of a single common prefix. Here two block types
  also constrain the entire composition by (1). There is no
  argument forcing a general orbit to use only two types.
* A collision gives preperiod ≤Kn and eventual period ≤Kn in
  individual steps. On a cycle of least period p it yields
  p dividing (j−i)n, where i<j are the colliding indices.
  This does not bound periods without the tile and size hypotheses.
  The mirror cycles through 5 and 17 have periods 3 and 11.
  For +5, starts 1,5,19,23,187 have periods 3,2,5,5,27
  respectively by direct iteration. In each case taking n a
  multiple of the period gives just one block and X₀=X₁.
  For arbitrary n the boundaries repeat after p/gcd(p,n)
  blocks. Nothing separates these controls from b=1 here.
* As a finite arithmetic check, take n=1 through 4, every
  ordered pair of distinct n-bit words and every five-label
  string for (a,b)=(3,1),(3,−1),(3,5),(5,1),(7,1),(11,−3).
  Recover x modulo D^5 by starting at zero and inverting the
  block equations backwards modulo successive powers D through
  D^5. In all 59,520 cases v₂(E)<n and the rational difference
  between R and the five-term sum has valuation ≥5n−v₂(E).
  This tests normalization only. It does not evaluate K.
