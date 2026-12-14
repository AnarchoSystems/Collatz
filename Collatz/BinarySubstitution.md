# How long can a parity prefix follow a binary uniform substitution?

**Paper theorem.** Fix an odd integer b. At even inputs halve, and
at odd inputs use (3x+b)/2. Observe parity before each step and
use only positive integer segments. Let w be a one-sided fixed
word of a substitution σ directly on {0,1}, whose images both
have length L≥2. Suppose w is not ultimately periodic.

For x≥1 and any shift s≥0, the number of consecutive parity bits
from x agreeing with w beginning at position s is at most

    C (1 + s + log₂ x).                                             (1)

Here C is effective given σ, the first letter of w and b. In
particular no infinite agreement is possible, even starting at
a later cut of an orbit. This does not treat arbitrary codings
from larger alphabets. The proof below is independent of
[#75](https://github.com/AnarchoSystems/Collatz/pull/75), which
checks a related finite lemma in Lean for equal weights. The
unequal-weight argument here has not been formalized.

## A finite test on five blocks

Allow signed integer states and an odd translation c for this
lemma. Suppose the first 5n parity bits consist of five consecutive
length-n blocks chosen from two words. Write

    X_i = state after i·n steps,      D = 2^n,      M = |X₀|+|c|.

Let g be the smaller of the two slopes 3^u, 3^v, where u,v count
ones in the respective words. Put R=3^|u−v|. Thus these are the
numerators of the block multipliers with common denominator D.
Assume

    4 R M 27^n < 32^n.                                             (2)

Then either two of X₀,…,X₃ coincide or

    X₁ + X₃ = X₂ + X₄.                                             (3)

In particular, when both increments X₂−X₁ and X₄−X₃ have the
same strict sign, a repeat is forced.

**Proof.** By composing the branches,

    D X_(i+1) = A_i X_i + C_i      for 0≤i≤4,

where the label at i determines both the odd A_i and the signed
correction C_i. Each step satisfies |Y'|+|c| ≤ (3/2)(|Y|+|c|).
Hence |X_i| ≤ M(27/8)^n for i≤3. We need no height estimate
at X₄ or X₅.

If an adjacent pair of labels repeats, composition over those
two blocks gives identical coefficients with odd numerator and
denominator D². The starts are congruent modulo D² and by (2)
their difference has absolute value below D². They are equal.

Otherwise the five labels are 00110, 01100, 11001 or 10011,
as seen by listing binary strings using each adjacent pair once.
In indices 0 through 3, the even and odd slots each contain
both labels. The same holds in indices 1 through 4. Set

    Z = X₁−X₂+X₃−X₄,
    Q = Σ_{i=0}^3 (−1)^i (A_i/g) X_i.

The first balance cancels the corrections in the alternating sum
of equations **0 through 3**, so D Z = g Q. For the second
balance, equal labels imply X_i ≡ X_j modulo D by subtraction
and oddness of the common numerator. Pairing opposite signs
with equal labels in **1 through 4** gives D dividing Z.
This uses the fifth block. As g is odd, D² divides Q. But

    |Q| ≤ 4 R M (27/8)^n < 4^n = D².

Thus Q=Z=0, proving (3). The cancellation and size arguments
allow either sign of the correction.

## Three finite preparations

**1. Recover alignment.** To handle a shift s, prepend the s
omitted bits, working backwards from x in the rationals. A zero
uses 2z and a one uses (2z−b)/3. They have odd denominators
and the prescribed parities. Multiply throughout by q=3^s.
This gives a signed integer trajectory with c=qb and the same
parities because q is odd. From time s onwards the states are q
times the positive observed states. The initial size satisfies

    M ≤ 6^s (x+|b|),

since each inverse increases |z|+|b| by at most a factor two.
The alignment is always at index zero of w, independent of scale.

**2. Distinguish seven tails.** Compute J≥7 such that for every
0≤i<j≤6 some h≥0 satisfies j+h<J and w_(i+h)≠w_(j+h).
This search terminates since equality of any two infinite tails
would give ultimate periodicity. Prefixes are computable by
iterating σ on the first letter. The two images must differ, as
identical images would give a periodic fixed word. Thus σ and all
its powers are injective on finite words by cutting at fixed length.

Take n=L^m>s. Suppose the aligned trajectory matches Jn bits.
In the decomposition w=σ^m(w), tile i is σ^m(w_i). There
can be no equal future parity sequences from boundaries i·n and
j·n for 0≤i<j≤6, since the finite witness h would give two
different tiles in the matched portion. Here and below equality
of futures is tested by continuing the integer rule, which is
defined also outside the positive segment.

In particular no boundary states among these seven can coincide.
Moreover, the n inputs of tile 1 are pairwise distinct, and so
are those of tile 3. Indeed, repetition inside either tile would
make parity periodic from time 4n with some period p≤n. Among
tiles 4,5,6 two coincide. Their parity tails then agree for at
least p bits, so agree forever by periodicity. This contradicts
the witness. This argument needs no bound on runs of one letter
in a nonprimitive substitution.

**3. Estimate weights.** Let a and d count ones in σ(0) and σ(1).
Write u_m,v_m for their counterparts under σ^m, starting with
u₀=0,v₀=1. Counting letters gives

    u_(m+1) = L u_m + a (v_m−u_m),
    v_(m+1) = L u_m + d (v_m−u_m).

If |d−a|=L the images are opposite constant words. They either
exchange initial letters, precluding a fixed word, or preserve
them, forcing a constant fixed word by iteration. Otherwise
put ρ=a/(L+a−d). Summing the recurrence gives

    u_m = ρ (L^m−(d−a)^m),      v_m = u_m+(d−a)^m.

This covers equal weights and reducible substitutions. The log of
R is |d−a|^m log 3, which is o(n). Both weights divided by n
approach the same rational ρ. It differs from log₃ 2 by unique
factorization. The strict gap can be bounded effectively, for
example by comparing 3^a with 2^(L+a−d).

## Proof of the match bound

Write log for natural log. Set δ=|ρ log 3−log 2|>0.
For all sufficiently large m, both log(A_i/D) have the same
sign and absolute value at least δ n/2. For tile i=1 or 3
the unscaled states y are positive and distinct within that
tile by preparation 2. Thus

    log(X_(i+1)/X_i) = log(A_i/D) + Σ_{odd inputs y} log(1+b/(3y)).

For fixed b, |log(1+b/(3y))| ≤ C_b/y when 3y+b>0.
For y>|b| use |log(1+z)|≤2|z| for |z|≤1/2. The remaining
positive cases are a finite list. Therefore each error sum is
at most C_b(1+log n) in absolute value by the harmonic sum.
It is eventually less than δ n/2. This gives strict increase
across both tiles above the critical density and strict decrease
across both below it. Either way (3) fails. A boundary repeat is
also impossible, so the five-block lemma contradicts a Jn match
as soon as (2) holds.

To see effectivity and the rate, put η=log(32/27)>0. Choose a
fixed threshold m₀≥1 making the drift estimates strict and
log R ≤ η n/2 for all m≥m₀. This is possible effectively by
geometric decay of (|d−a|/L)^m and monotonicity of (1+log n)/n.
Use the first m≥m₀ with

    n=L^m > max(s, 2 log(4·6^s (x+|b|))/η).

Then (2) holds. The first such power is at most the larger of
L^(m₀) and L times the displayed threshold. Therefore the original
match has fewer than Jn−s bits, proving (1).

**Scale of the result.** For each prescribed h-bit parity word
there is a positive start at most 2^h realizing it for b=1.
Inductively an h-bit prefix fixes one class modulo 2^h. Its
two lifts modulo 2^(h+1) give opposite parities after h steps
because the composed numerator is odd, starting with the empty
prefix modulo one. So for a fixed shift the maximum match for
starts up to 2^h is at least h and at most O(h+1). This worst-case
statement does not estimate matches at a typical start.

## Scope and checks

* **Escape.** No escaping positive orbit can have such a parity
  tail. No mechanism here forces any given orbit to admit a
  substitution description. Automatic sequences given by coding
  a larger alphabet can use more than two blocks.
* **Cycles.** The infinite itinerary of an integer cycle is already
  periodic. The finite estimate also limits accidental matches on
  a cycle. It supplies no general bound on cycle length.
* **Controls.** The sign enters the logarithmic error, but its
  absolute value suffices. This argument treats b=1, −1 and 5
  together. The mirror cycles through 5 and 17 and the +5 cycle
  through 23 have periodic words outside the aperiodicity hypothesis.
  As a finite check take images 0→00110111 and 1→11111110 with
  first letter 0. The frequency is 5/6. The first ten letters
  0011011100 distinguish all seven tails in the sense above.
  At power m the two block weights differ by 2^m. A second example with
  images 00110 and 11010 has frequency 1/2 and J=11
  (prefix 00110001101, also starting at 0). These
  checks illustrate both drift directions.
* **Multiplier.** Replacing 3 by a larger odd a in the crude
  three-block height step would require (a/2)³ < 4, since the
  modulus is D²=4^n. Already (5/2)³=125/8 exceeds 4. Thus
  the argument gives no corresponding claim for 5x+1 or 7x+1.

## Literature boundary

[Bernstein and Lagarias (1996)](https://doi.org/10.4153/CJM-1996-060-x)
study the 2-adic conjugacy that sends a digit stream to its
trajectory start. The periodicity question for rational starts is
much broader. [Adamczewski and Bugeaud (2007), §6](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf)
give transcendence criteria for low-complexity p-adic digit
streams, including irrational automatic expansions. Those concern
the number whose digits form the stream. Rationality of its image
under the Collatz conjugacy needs a separate argument.

[Sharpe's manuscript](https://github.com/msharpe248/collatz/blob/main/paper/rung1.tex)
gives a Mahler-method argument for 110 and 011, with an associated
Lean development. [rStation 16 v3, Theorem 1](https://rstation.ai/problems/collatz/papers/16)
claims an automatic-parity exclusion on positive rational orbits,
and treats much broader primitive and some nonprimitive morphic
classes. These manuscripts are comparison sources. No journal
peer review or independent proof verification is assumed here.
The [López–Stoll caveat](Envelope.md#literature-boundary) also
applies to shortcuts via the claimed critical lower density.
The point of the present proof is a finite match bound with an
elementary cancellation on two letters. We make no priority claim.
