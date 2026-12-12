# Positive translations as adversarial examples

Keep the even step x/2 and take (3x+b)/2 on odds. At b=1 this is the
usual shortcut map. The following laps are checked by `Family.examples`
in [Normalized.lean](Normalized.lean).

| b | Cycle |
| --- | --- |
| 5 | 1 → 4 → 2 → 1 |
| 5 | 23 → 37 → 58 → 29 → 46 → 23 |
| 13 | 319 → 485 → 734 → 367 → 557 → 842 → 421 → 638 → 319 |

In the last example the minimum exceeds 24b. The first two show that
a positive correction and a short cycle through 1 can coexist with a
disjoint cycle. In this note a cycle is primitive with respect to scaling
if gcd(x,b)=1. Its displayed return time need not be the least period.

## Two tests for a proposed cycle argument

For **any finite Boolean word** w and natural cutoff L, there is an odd
b>L coprime to 3 with a primitive cycle containing w. True means odd.
Concatenate any finite collection of words to get them on the same
cycle. There are two separate guarantees.

* [Family.periodic](Family.lean) allows any fixed positive q coprime to 6
  and ensures gcd(b,q)=1. Every value exceeds L.
* [Family.normalized](Normalized.lean) ensures every value exceeds Lb.
  Thus even uniformly tiny relative corrections can support cycles
  with arbitrary prescribed local parity data.

Here b varies with the request. These results do not give infinitely
many cycles at a fixed b, nor do they apply to escape. They are useful
for testing arguments that depend only on positivity, finite patterns
or small relative size. A method using a specific residue of b can
distinguish maps even when b is coprime to the modulus.

## How to build the adversary

For a return word of length t and odd count a let C be its affine
correction at b=1. Put D = 2^t − 3^a > 0. The return equation is

    D x = b C.

Reduce C/D to x/b. D is odd and coprime to 3 when a>0.
`Family.realize` proves that this integer equality forces the
intermediate parities, including the divisions by two.

For the first construction start with an odd step and w. Add a long
gap of zeros and enough ones to get 3^a ≡ 3 mod q. The number of
ones can be chosen before the gap. This makes C odd and allows
C > L·3^a. Append zeros so that 2^t ≡ 1 mod qC, with t arbitrarily
large. Then D ≡ −2 mod q and gcd(C,D) divides 3^a−1. Thus x>L
and b can be taken large enough to keep the whole initial segment
above L after the first odd step. The final halvings end at x.

For the second construction choose powers with

    0 < (3L+1)D ≤ 3^a,    D > L².

[Power approximation](Powers.lean) supplies a close ratio above 1.
Raising both powers to a common large exponent m gives a gap of at
least m. Choose the initial accuracy depending on m, which also leaves
room for all required odd and even steps. Complete w in two ways with
the same counts, ending in 10 or 01. The corrections differ by
2^(t−2). The reduced denominators b₁ and b₂ satisfy D ∣ b₁b₂ since D
is odd. At least one denominator exceeds L.

On rotating the chosen word, the new correction always satisfies
3C ≥ 3^a from its first odd step. Thus at every point

    3 D x = 3 b C ≥ b 3^a ≥ b (3L+1) D,

which proves the normalized floor.

## Where a Collatz proof needs more

`Family.denominator` proves that for a primitive return, D divides
mC exactly when b divides m. In particular b=1 requires **complete
cancellation** of D against C. The adjacent swap prohibits two such
completions with D>1, but leaves one possible. An argument would have
to rule out every nontrivial word with complete cancellation, including
the case D=1. Padding or swapping a word changes its cycle and cannot
be assumed to preserve integrality at b=1. This is a cycle question.
A proof of Collatz must separately exclude nonrepeating escape.
