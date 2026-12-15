> Original paper from [PR #168](https://github.com/AnarchoSystems/Collatz/pull/168). See the [edited research note](terminal-excess.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# A third logarithm in the excess at the first power of two

15 December 2026. **Paper construction with a checked Lean path lemma.**
For a positive odd start q>1 reaching 1, let 2^E be the first power
of two on the ordinary 3x+1 trajectory, including the unhalved odd
outputs. How much larger than 3q can this power be?

Write β=log₂(3/2), L₁=log₃ E, L₂=log₃ L₁, L₃=log₃ L₂.
For infinitely many q,

    E − log₂(3q) ≥ β L₁ + β L₂ + 0.006 L₃.                    (1)

The first two terms up to O(1) occur in
[Wren, paper 105, §3.4](https://rstation.ai/problems/collatz/papers/105)
via one gap two among gaps one before the final jump. The construction
here gains an unbounded additive amount over that lower bound. It
does not assert an upper bound on the one-break family. The leading
constant remains below the heuristic record coefficient 1/2 for
log₂ E in §3.2 of that paper.

The idea is to move several gap twos near the **source**. Their
effect on a discrete logarithm becomes additive. A free length
parameter supplies every unit multiplier for this sum. A covering
estimate then works for whatever translation the remaining digits
of the discrete logarithm produce.

## 1. The inverse word

Write y=(2^E−1)/3 with E=1+3^b, b large. Undo n=b+a+1 odd
transitions starting at y. An inverse gap g takes z to
(2^g z−1)/3. In the coordinate X=z+1, the two updates are

    gap 1: X ↦ 2X/3,          gap 2: X ↦ (4X−2)/3.

The first b inverse gaps are one. In the remaining a+1 positions
numbered 0,...,a use gap two exactly at

    j₀=0,    j_i=a+1−r_i   (1≤i≤k),
    R≥r₁>...>r_k≥1,         a≥2R,    b≥a.

Denote the coordinate after the b gaps by X_b. Unrolling the
remaining updates shows that they end at an integer precisely when

    2 X_b ≡ 1 + D   (mod 3^(a+1)),
    D = ∑_{i=1}^k 3^j_i / 2^(j_i+i).                            (2)

Indeed the final coordinate is 2^(a+k+2)/3^(a+1) times
X_b−(1+D)/2. Here and below division by units in a congruence
uses their modular inverses. A denominator divisible by three
at any intermediate update cannot disappear under later updates,
so final integrality suffices. All predecessors are odd, and
an integral predecessor of an odd z≥3 is again ≥3.

## 2. A finite linearization

Put l_h=((−2)^(3^h)−1)/3^(h+1) for h≥0. Cubing gives

    l_(h+1) = l_h + 3^(h+1) l_h² + 3^(2h+1) l_h³.

Thus l_h ≡ −1 mod 3 and l_h stabilizes modulo every power of
three. Write l for the compatible residues. In particular l_h
can be used modulo 3^(h+1). Exactly

    X_b = 2^b (2^E+2)/3^(b+1) = −2^(b+1) l_b.

Hence (2) reads 2^b ≡ −(1+D)/(4l) modulo 3^(a+1). Since
−1/(4l) ≡ 1 mod 3, take B in [0,3^a) with

    4^B ≡ −1/(4l)   (mod 3^(a+1)).

Such B exists uniquely because 4 has order 3^a, also immediate
from the l_h formula by squaring (−2)^(3^h). For s≥0,

    4^(3^(a−R) s) ≡ 1 + 2·3^(a−R+1) l s   (mod 3^(a+1)).

Indeed 2(a−R+1)≥a+1, so higher binomial terms vanish. Consequently
it is enough to take

    Q = 3^R,    A = 2^(−a−2)/l mod Q,
    V = ∑_{i=1}^k 3^(R−r_i) 2^(r_i−i) mod Q,
    s = A V mod Q,
    b = 2 ((B + 3^(a−R) s) mod 3^a).                          (3)

The last residue is taken least nonnegative. Substitution gives
2·3^(a−R+1) l s ≡ D mod 3^(a+1). We will ensure b≥a.

## 3. Covering a circle independently of B

There are M=binom(R,k) distinct V. In two different lists the
largest r on which membership differs gives the first differing
ternary place R−r, since all larger entries and their indices
agree. Likewise each residue modulo 3^(R−t) has at most 2^t
preimages, since it determines all entries r>t.

For some unit A modulo Q, the M points (A V mod Q)/Q have interval
discrepancy O(R/√M) on the circle. Here discrepancy means the
supremum absolute difference between the proportion of points
in an arc and its length. To prove this take

    S_h(A) = (1/M) ∑_V exp(2πi h A V/Q),       1≤h<Q.

Averaging |S_h|² over **all** residues A gives the proportion
of pairs with h(V−V') ≡ 0 mod Q by orthogonality. For t=ord₃ h
this is at most 2^t/M. Restricting to units raises the bound
by at most 3/2. For any interval of consecutive grid residues,
its normalized Fourier coefficient at h is at most
1/min(h,Q−h) by geometric summation. The constant term differs
from the arc length by at most 2/Q. Finite Fourier inversion
and Cauchy–Schwarz therefore bound the expected discrepancy by

    2/Q + O(1/√M) ∑_{1≤h≤Q/2} 2^(ord₃(h)/2) / h
        ≪ R/√M,

since grouping by t costs O((1+ln Q)∑_{t≥0}(√2/3)^t).
The absolute Fourier sum bounds every arc at once.

Now take a between Q and 2Q. The values A in (3) run through
all units because 2 has order 2·3^(R−1) modulo Q. Select a
giving the discrepancy bound. This fixes B too. The point
b/(2·3^a) is exactly the translate of s/Q by B/3^a modulo one.
Thus for any d with R/√M=o(3^(−d)) a choice of list puts

    3^(−d) ≤ b/(2·3^a) < 2·3^(−d).

This step uses no distribution assumption on B. In particular,
if d=O(R) then b≥a for large R and log₃ b=a−d+O(1).

## 4. Paying for the extra gaps

Take k=floor(R/44) and d=floor(0.0493 R). The condition above
holds by Stirling's formula, since

    H₂(1/44)/(2 log₂ 3) > 0.04936,

where H₂ denotes binary entropy in bits. All transitions are
now integral. In the original z coordinate each inverse step
is strictly smaller than multiplication by 2^g/3. Their endpoint
q therefore satisfies

    q < (2^E/3) · 2^(k+1) (2/3)^(b+a+1).

Conversely each inverse step is at least z/3, so q tends to
infinity and log₂ q = E + O(b+a). The forward ordinary path
has its first power at 3y+1, because encountering an earlier
power would force y to be a power, impossible for odd y>1.
Thus

    E − log₂(3q) > β(b+a+1) − k − 1.

We have L₁=b+o(1), L₂=a−d+O(1) and L₃=R+O(1) from
Q≤a≤2Q. Since 0.0493β−1/44 > 0.0061, this proves (1).

In particular for J₁(M) of paper 105, along M=q the same bound
holds with E on the left replaced by J₁(M), and the iterated
logs on the right evaluated at log₂ M by monotonicity.

There is also a consequence conditional on the reciprocal
predecessor-density floor and canonical-law comparison in
[paper 105, facts F1 and §2 on periodic roots](https://rstation.ai/problems/collatz/papers/105).
The odd basin of y contains that of a unit ≤ 5q, using q itself
if a unit and 4q+1 otherwise (same next odd value, and n≥1).
Thus d_y ≫ 1/q. For the canonical inverse law at 1 the atom
at the noncycle parent y is ≫ d_y directly by the per-parent
formula [paper 102, (28)–(29)](https://rstation.ai/problems/collatz/papers/102)
and [paper 12, (23)](https://rstation.ai/problems/collatz/papers/12).
Consequently along this sequence

    y P_h(1,y) ≫ 2^(β L₁ + β L₂ + 0.006 L₃).

This is compatible with every upper exponent strictly below one.

## Checks and boundaries

[TerminalPower.lean](../TerminalPower.lean) checks that the cleared
inverse identity for a word of gaps one and two realizes a shortcut
path (realize), and that no power occurs on this path up to and
including y when 3y+1=2^E and y>1 (first_power). A gap one is
false, a gap two true, with the terminal end of the word first.
The theorem example82 checks the path to the parent in Wren's
E=82 example. The asymptotic construction, Fourier estimate and
inverse-density application are paper arguments.

For R=1,...,10, a=2R,...,2R+8, all subsets of {1,...,R},
18414 exact tests checked distinctness within each size, the
stabilized unit and (3) against the full congruence. Among them
31 cases with a≤b≤500 also passed direct modular inverse iteration
from 2^E modulo 3^(a+b+2). The case with a≤b≤10 passed a full
integer round trip. Separately all R≤6 and sizes passed the
projection multiplicity bounds, with 4738 unit/size cases checking
that the scaled sets retained their cardinality.

For the mirror the same E is even, so (2^E+1)/3 is not integral.
For +5, (2^E−5)/3 also fails integrality. Scaling the classical
path by five instead gives five times the powers, not the claimed
terminal event. These checks distinguish this exact endpoint
construction only. It produces trajectories that reach 1, with
no exclusion of a disjoint cycle or an escaping trajectory.
