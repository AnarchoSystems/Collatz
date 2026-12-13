# The order of cycle states

[Range.lean](Range.lean) checks an unconditional restriction. For any
positive nontrivial ordinary cycle let m and M be the least and greatest
states, including the even ones. Then M ≥ 3m+5. The proof does not
assume a least period or an upper bound on the number of parity blocks.

Suppose M≤3m. The minimum is odd and the maximum even. Odd inputs
are below 2m and even inputs at least 2m. All images of even inputs
lie below all images of odd inputs. Thus T(M), T(m) are adjacent in
the sorted set of cycle values. Two adjacent states with the same
parity map to adjacent states in the same order. Every cycle state
has a predecessor in the set, so none can slip into the gap.

Follow this pair for i steps with j odd steps up to the first parity
difference. Such a difference exists because equal parity blocks
force congruence modulo powers of two. At that cut the lower member
u is odd and the upper v even. They must map to M and m respectively.
Writing d=v−u gives

    4 (T(m)−T(M)) = 3d+1,
    2^(i+2) d = 3^j (3d+1).

Hence 3^j divides d. Put d=3^j z. Then (2^(i+2)−3^(j+1))z=1.
By `Invariants.unit_denominator`, i=j=0 and z=1. This gives m=1, M=2.
For larger cycles M>3m, and the maximum comes from an odd input,
so 2M ≡ 1 mod 3. Since M is even and m odd, M−3m ≥ 5.

## Controls

* The cycle through 1 has m=1, M=2, exactly the exceptional case.
* The mirror cycle through 5 has m=5, M=10, verified by `mirror_test`
  and `Mirror.cycle_5`. The signed equation has −1 where the proof
  needs +1. The cycle through 17 reaches 136 and already passes the
  range test.
* At translation +5 the primitive cycle 23,37,58,29,46 fits inside
  [23,69]. The final product in the proof can be 5. This calculation
  by hand explains the use of translation one.

An escaping orbit has no maximum. A large range alone is compatible
with many possible cycles. The next question is how tightly M can
approach 3m from above as the minimum grows.

## The surplus has a large power of two in its predecessor

[Band.lean](Band.lean) checks `Range.surplus` and `Range.square`.
Write R=M−3m for a nontrivial ordinary cycle. Some k≥1 satisfies

    2^k divides R−1,       m ≤ 2^k R.

In particular m ≤ R(R−1). For two distinct states x<y in the band
3m≤2x,2y≤M, let i be their first differing parity time. Their
difference is divisible by 2^i. Write N=2^(i+1), A=3^a where a is
their common odd count up to that time. The odd state at the split
is at most 2M/3, and the even state is at least 2m. The ordinary
affine error estimates therefore give

    9Am ≤ 2NM,      2Nm ≤ A(M+N).

Since N≤2(y−x)≤R, comparing 3A with 2N gives m≤NR. In the case
2N−3A=1, use the unit denominator lemma to get N=2. Apply this
argument to x=T(m), y=T(M). Their doubled difference is R−1.
This argument uses `wide` to put the two distinct images in the band.
It needs no Diophantine conjecture and has no implication for escape.
