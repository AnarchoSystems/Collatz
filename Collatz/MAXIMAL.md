# A ternary test for a least bad start

[Maximal.lean](Maximal.lean) gives a necessary condition on every prefix
of a least bad start, whether its forward trajectory cycles or escapes.
At b=1 every ternary-compatible word leading to a positive target y
comes from a positive integer. Indeed the affine identity gives an
integer start, and a nonpositive integer stays nonpositive on the
signed extension. The proof uses natural arithmetic in no_cross and lift.

For any prefix w of length t and weight a write C(w) for the correction.
Replace w by any word v of the same length and weight with
C(v) ≡ C(w) mod 3^a. It reaches the same y in t steps starting at
x + (C(w)−C(v))/3^a. By minimality C(v) ≤ C(w). Thus the prefix
maximizes its correction within its ternary class. The theorem cost
also permits a different length and weight for v.

## Positive factory control

At b=47 the start 5 returns at time 18 with seven odd steps. The power
gap exceeds b. Every positive ancestor of any point of this orbit is
at least 5, since z^23 mod 47 is invariant and separates 5 from 0–4.
Yet the nine-bit prefix 110100100 has C=133. The word 100010101 has
C=619, an increase of 6·3^4. The putative alternative start is
5−6·47=−277. The positive lift has failed. See minimal47 and separator.

The b=2521 example in factory_example also fails the test, but 31
is only a cycle minimum. Do not use it as a component minimum.
The prefix test is not sufficient. In particular every all-odd word
is the only word of its length and weight. Finite tests alone can
never rule out all choices of initial rise length.

## The mirror survives indefinitely

[MaximalMirror.lean](MaximalMirror.lean) checks that **every prefix**
of the mirror cycle at 5 passes MaximalWord. Here is why. An increased
correction by j·3^a would produce a mirror trajectory from 5+j joining
the orbit at the same time with the same odd count. Until the two paths
agree, odd inputs on the cycle are at most 7 and odd inputs of the
other trajectory are at least 7. A smaller input would either be
trapped below 5 or already on the cycle. Distinct phases on the cycle
cannot merge. Thus the odd-step factor 3−1/z on the second path is
at least 20/7, while on the first it is at most 20/7. With the same
odd count the larger start cannot catch the smaller one. The Lean
proof clears denominators in the comparison.

For any T and B take x=2^T(B+11)−5. Through T steps the plus orbit
from x follows the mirror parity word. For t≤T and a odd steps,

    T₊^t(x) + T₋^t(5) = 3^a 2^(T−t) (B+11).

Every nonempty prefix has 3^a>2^t, so these positive starts stay
strictly above x at each observation time 1 through T. They pass
the maximum test simultaneously. This is long_survivors. The starts
depend on T. There is no single positive integer equal to −5 modulo
every power of two.

The distinction at 47 is real, but this test alone cannot give a
uniform finite certificate. For a stronger direction, cost permits
a different weight and length. Ask whether a competitor outside the
equal-length, equal-weight class can beat the 110 pattern before
its imitation horizon. A proposed proof for arbitrary positive
starts needs to use what happens when the initial bits run out.
