# Global compensation on rational shortcut cycles

Paper argument, 16 December 2026. Binary information units.
This tests whether entropy, many actual exits and a diagonal splice
tensor at a proper divisor can together force a contradiction.
They can coexist on **one orbit**, at arbitrarily large periods.
The obstruction is to this collection of tests. The full integer
divisibility problem remains open.

Use the shortcut x/2 or (3x+1)/2 on positive rationals of odd
denominator, with parity given by the numerator. For a t-bit word
of weight a use the [correction C](splice-syndrome.md), D=2^t−3^a.
If D>0 and a>0, the word closes at x=C/D. Indeed C/D modulo 2^t
specifies the word by ordinary parity lifting. The affine equation
gives return. All rotations follow this same rational orbit.
The reduced denominator b=D/gcd(C,D) stays fixed since D is
coprime to six. Equivalently, multiplying by b gives an integer
cycle for translation b.

## Result

There are infinitely many periods t, weights a and proper divisors
Q of D, with Q a power of five and Q ≫ t^(1/3), for which the
following hold simultaneously on exponentially many distinct
marked rational cycles of least period t.

1. All states have size Θ(tQ), with bounded maximum/minimum ratio.
   Their common denominator exceeds 2^(t/4).
2. C is divisible by Q at **every rotation**. In the block ensemble
   below this global test costs log₂ Q + o(1) bits of counting entropy.
3. At K=ceil(1.5 log₂ t), parity windows at a uniform cyclic date
   have Shannon entropy ≥ log₂ t − O(log log t).
4. More than c t^(1/10) dates for an absolute c>0 give a fixed-weight
   three-piece diagonal. A mixed word assembled from those dates
   has correction divisible by Q exactly when the three dates agree.
5. For every integer q in [√t,2√t] coprime to b, at k=ceil(log₂ q)
   the exit residue given the entry residue and odd count has entropy
   ≥ (log₂ t)/6 − O(log log t). Such q include a power of two.
   Rational residues mean multiplying the numerator by the modular
   inverse of the denominator. The pair of tests in 4 and 5 may use
   different moduli.

## Clocks and heights

Put α=log₃ 2. Take increasing integers s with
0<e=12sα−floor(12sα)<1/s, using lower continued fraction convergents
of the irrational 12α. Choose Q the largest power of five ≤ 1/√e.
Put j=4Q, t=12sj and a=j floor(12sα). Then t < 1200 Q³,
αt−a=je=Θ(1/Q) and D=Θ(2^t/Q). Both exponents are multiples of
φ(Q), so Q divides D. In particular Q≤t and D>Q eventually.

Split into B=t/12 blocks. Prescribe cumulative weight floor(ia/B)
at boundary i. Each block eventually has 7 or 8 ones. Choose
independently and uniformly among all permutations in each block.
The ensemble size F is at least 495^B > 2^(2t/3).
Every circular interval of length l has weight αl+O(1) by the
boundary rule and the bounded partial blocks. Each of the a terms
of C divided by 2^t is therefore Θ(1), since it equals half the
multiplicative slope of the suffix after that one. This proves
the height estimate uniformly over all rotations.

## A long free run randomizes its contribution

For any run of r consecutive free blocks, the law of its correction
modulo Q differs pointwise from uniform by at most

    exp(−c₀ floor(r/L)),      L=1+ceil(log₂ Q),

for some absolute c₀>0. To see this, fix a nonzero frequency and
take its centered residues z_i after multiplication by the correction
coefficient of each block. These coefficients are powers of 2 times
powers of 3, hence units. Successive residues satisfy
3^h z_(i+1) = 2^12 z_i modulo Q, with h the next block weight.
If L consecutive absolute values were below Q/(2^12+3^8), every
such equality there would hold over the integers. This forces
3^(7(L−1)) to divide the first nonzero centered residue, impossible.

At a large residue use two permutations of the block that differ
only by exchanging 10 and 01 at the **last** pair. Their corrections
differ by 2^10. To avoid a wrap in this argument, apply the preceding
large-residue argument to the centered representatives of **2^10 z_i**
instead, which satisfy the same recurrence. The two phases then have
a fixed positive angular separation. Both atoms have probability
at least 1/792. The triangle inequality grouping these two terms
saves an absolute factor below one in that block. Independence and
Fourier inversion prove the estimate, also after multiplication by
a unit and addition of a fixed residue.

In particular any run of length ≫ t^η for fixed η>0 gives point
probabilities (1+o(1))/Q, uniformly. Thus C=0 modulo Q selects
(1+o(1))F/Q words. Every rotation also passes by the rotation identity
in the splice note. Conditioning on this event changes probabilities
of any specification of two O(log t)-bit windows by a relative o(1),
since a long untouched run remains. This is a joint counting cost,
not an independent charge of log Q at every date.

## Entropy and genuine period

Two disjoint K-windows match with probability O(2^(−2K/3)).
For separated windows expose one and use the independent full blocks
inside the other. The same bound holds for adjacent disjoint windows
by ignoring both boundary blocks. Conditioning on C=0 modulo Q
preserves the bound. Pairs of overlapping windows occupy O(K/t)
of all ordered pairs. So the expected empirical collision probability
is O(log t/t). By Markov's inequality, except for a vanishing fraction
it is at most (log t)²/t times a fixed constant. Jensen's inequality
gives claim 3.

Words of smaller period number at most t 2^(t/2). The number with
reduced denominator ≤ 2^(t/4) is O(tQ·2^(t/2)) by counting possible
numerators for each denominator in the height range. A starting
rational determines its word. Both exceptional counts are o(F/Q).
Distinct rotations may be identified at a further cost of at most t.

For claim 5 use three successive k-blocks. Their concatenation
contains a K-window. Reveal the entry residue once, then the weight
and exit for each block. These determine each correction modulo q.
The full correction has O(k) possible lifts since the real range
ratio is bounded and 2^k ≤ 2q, as in [orbit coding](orbit-residue-entropy.md).
The weight and lift therefore cost O(log k) bits per block.
The word follows by parity lifting. Stationarity gives
log₂ t − O(log log t) ≤ log₂ q + 3 H(exit | entry, weight)
+ O(log k), proving claim 5.

## The same orbit supplies a diagonal

Cut at floor(t/3) and floor(2t/3). Choose floor(t^(1/10)) evenly
spaced integer dates in the first twelfth of the lap, separated
by Ω(t^(9/10)). The three weights have only O(1) possibilities
by the interval estimate. Retain the largest common weight class.
This selection is deterministic given the words, so the probability
bound below takes a union over all candidate triples before selection.

For three different-source pieces (dates i,j,k not all equal), view
their intervals on the original circle. At the three joins the
signed gaps are j−i, k−j, i−k. Some gap is positive and of length
Ω(t^(9/10)). There is also a region of length Ω(t) covered just
once, for example in the middle of the first piece. Select long runs
of complete blocks in one uncovered and one singly covered region.
Expose all other blocks. Weights of both free runs are fixed.
The mixed correction depends on the singly covered run with a unit
coefficient and ignores the uncovered one. Hence its probability
of vanishing modulo Q is at most (1+o(1))/Q. After revealing that
run the original correction still vanishes with probability at most
(1+o(1))/Q by the uncovered run. Divide by the probability of the
original constraint. The conditional probability of a foreign hit
is at most (1+o(1))/Q. The union bound costs O(t^(3/10)/Q)=o(1).
All equal-date triples pass. This proves claim 4 and completes the
simultaneous construction.

## Boundary of the result

On this ensemble the full test D | C has at most O(tQ) hits, by
the height estimate and determinism at an integer start. Imposing
that last condition could therefore consume essentially all the
remaining counting entropy. The proof does not distinguish zero
hits from one. The rational examples satisfy the shortcut exactly,
including all overlapping windows, but they fail the full test.
In particular the proper-divisor diagonal cannot substitute for
the integrality constraint. No assertion about escape follows.

[Finite certificate and scope](../../obstructions/compensation-shadow/).
