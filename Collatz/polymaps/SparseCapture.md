# Sparse changes with bounded entry time

**Paper theorem.** For every ε > 0 there is a fixed residue map of
degree at most two on the positive integers that halves evens and
agrees with the ordinary shortcut on at least 1−ε of the odd inputs
in natural density. For this single map, hitting 1, boundedness and
tending to infinity are each PSPACE-complete on **all positive binary
inputs** under polynomial-time many-one reductions. Each has a
deterministic linear-space algorithm.

The complexity input is the [fixed quadratic construction](FIXED_SPACE.md),
a paper result. Its last paragraph embeds hard instances but leaves
outside starts uncontrolled. Here a sparse family of odd classes
directs every orbit into the simulation. We give both the construction
and a lower bound for entry tests with bounded delay.

## 1. Two kinds of odd classes

Write T for halving on evens and (3x+b)/2 on odds. Take b = 1 for the
theorem. The entire argument also works for b = −1 and b = 5.
Let w(x) record the parities at times 0 through h−1 under **T**, in
time order. This gives a bijection from residues modulo 2^h to h-bit
words. Indeed, adding 2^h preserves the first h bits and changes the
state after i ≤ h steps by 2^(h−i) times the product of the first i
branch multipliers, each 1 or 3. Thus it flips the next bit. Starting
with the empty word proves the assertion inductively. Every finite
word has a positive representative, including the zero residue.

Fix h ≥ 3, D = 2^(h−1), and any total positive-integer map F.
Set E(n) = 1+D(n−1) for n ≥ 1. Define G in priority order.

1. For x ≡ 1 mod D, put G(E(n)) = E(F(n)). This reserves residues
   1 and 1+D modulo 2^h. Call this invariant set the code.
2. On remaining odd classes, select w if its initial run of ones
   attains the maximum run length of ones anywhere in w. Count
   truncated runs and allow ties. For selected x = 2^h j+r with
   0 < r < 2^h, put G(x) = 1+Dj.
3. Else put G(x) = T(x).

The **entry set** consists of the code and the selected classes.
The entry decision uses only h bits. If F is polynomial of degree
at most d in the class quotient modulo M, refine to modulus 2^h M.
On each refined code class the decoded input is affine in the new
quotient with increment 2M, hence the source class is fixed and its
quotient is affine too. Thus G has degree at most max(1,d).
One can extend G to zero by halving there.

## 2. Capture and a necessary density

Starting odd outside the entry set, let k be the initial run length.
Some strictly longer run begins at offset i with 1 ≤ i < h. Unless
entry occurs earlier, G follows T to that odd state. The new window
starts with at least k+1 ones, even if the longer run ended at the
old window boundary. Repeat from there. There are at most h−1 such
advances since a window of h ones is selected or already coded.
One further step suffices from a selected state. The first code time
τ therefore satisfies

    τ ≤ v₂(x) + (h−1)² + 1.

Only the initial removal of factors of two depends on the input.
No conjecture about eventual behavior of T enters this proof.

**Exact worst delay for this rule.** From an odd start the first
entry time is at most

    Lₕ = q(h−1) − q(q+1)/2,    q = floor((h−2)/2).

Indeed a failed run of length k needs room for a zero and k+1
more ones. Thus k ≤ q and the next longer run starts by h−k−1.
Sum over the distinct failed lengths. This gives 77 at h = 16.

For the ordinary shortcut and h ≥ 5 this is sharp even with the
reserved classes. Concatenate the blocks

    1^k 0^(h−2k−1)    for k = 1,…,q,

then append q+1 ones and h zeros. Superscripts denote repetitions.
Each block starts exactly h−k−1 positions before the next run.
The next run fits in the window from every one in the current
block and beats its remaining run length. None of these earlier
ones is a code position. Indeed, code positions start with the
alternating h−1 bits of the orbit of 1. A nonfinal one of a run
starts with 11. Its last one starts with 100 if there are at
least two zeros, and with 1011 otherwise. Even positions cannot
enter either. The final run is selected at offset Lₕ. The parity
bijection realizes this entire finite prefix. This quadratic delay
is a property of the specific rule, with no optimality claim over
other entry tests.

Conversely, let U be any union of odd residues modulo 2^h such that
every positive odd start under T visits U by some common finite
time L, allowing time zero. Equivalently one may change the dynamics
on U while leaving T unchanged before the first visit. The words of
U must meet every rotation class of nonzero h-bit words. Rotate to
start at a one and repeat the word to length L+h. A positive odd
representative of that finite prefix sees only rotations up to time
L, forcing a hit. Each rotation class has size at most h. Hence

    |U| ≥ ceil((2^h−1)/h).

This uses finite prefixes, with no assertion that a periodic parity
sequence belongs to a positive integer orbit. The bound concerns
entry tests with this memory and uniform delay. It need not hold
for a mere hardness embedding or for input-dependent delays.

## 3. Counting the changes

Use fair independent bits, justified by the bijection. Let p be the
probability among **all** words that the word starts with one and
its initial run is longest, including ties. An initial run of length
k < h followed by zero costs probability 2^(−k−1). In the remaining
h−k−1 bits there can be no pattern consisting of zero followed by
k+1 ones. For a block of length 2^(k+3) consider just the first
m = 2^(k+2) starting positions. Each occurrence has probability 1/m.
Overlapping occurrences are incompatible and disjoint ones independent.
The union probability is at least

    m/m − binom(m,2)/m² ≥ 1/2.

When k+1 ≤ h/2, there are at least floor(h/2^(k+4)) independent
whole blocks. The avoidance probability is at most 2 exp(−tₖ)
where tₖ = h ln(2)/2^(k+4). This suppresses short initial runs below
the log₂ h scale. Very long initial runs are already rare. Indeed,

    Σ 2^(−k) exp(−tₖ) ≤ 32/(h ln 2),

summing over k ≥ 1, since t exp(−t) ≤ 2(exp(−t/2)−exp(−t))
and tₖ₊₁ = tₖ/2. All remaining cases, including all ones, require
at least floor(h/2) initial ones. Thus the entry fraction among odds
is at most

    2p + 2^(2−h) ≤ 64/(h ln 2) + 2^(1−floor(h/2)) + 2^(2−h).

This explicit bound tends to zero. The actual disagreement fraction
is at most this large. In this construction it is also Ω(1/h).
Discard at most two code classes from the lower bound in §2. On
every remaining entry class the selected rule has slope 1/2 versus
3/2 for T, so at most one point agrees per class. Natural densities
exist for polynomial residue maps by comparing polynomials on each
refined class. No bound on coefficient distance or table size follows.

## 4. What the simulation preserves

Let G^τ(x) = E(n). Then G^(τ+t)(x) = E(F^t(n)) for all t ≥ 0.
Several classes may enter at the same point. No outside point can
repeat before entry, since that would prevent capture. Consequently

* Every cycle lies in the code and has exactly its source least
  period. Pure return is impossible outside. On eventually periodic
  orbits the transient is τ plus the source transient.
* Hitting 1 is exactly hitting 1 from n under F, since E(1) = 1
  and no earlier state is coded. This includes entry directly at 1.
* Boundedness and tending to infinity transfer in both directions.
  On integers a repeated value forces eventual periodicity, while an
  injective orbit eventually leaves every finite set. Along the coded
  tail the height is exactly 1+D(F^t(n)−1), changing binary length
  by at most h−1 bits. Each simulated step takes one map step.

Now take F from [the fixed-space theorem](FIXED_SPACE.md). The
reduction n ↦ E(n) adds constant length for fixed h and transfers all
three hardness results. For an arbitrary N-bit input strip its even
prefix, then perform at most (h−1)²+1 further steps to first entry,
checking the code **before** each transition. Only affine outside
steps occur, each adding O(1) bits. Decode and apply the source
linear-space algorithms to at most N+O(h²) bits. This proves the
upper bounds for fixed h. Choosing h sufficiently large proves the
theorem. Neither pure-return hardness nor a runtime lower bound
follows from this argument.

## 5. Arithmetic scope and checks

If F itself uses binary guards and branches (an+c)/2 with positive
odd a, the code rule has numerator

    ax + D(c+a−2) + 2−a.

The selected rule has numerator x−r+2. Both divide by two, and
the code refinement still uses only a power of two. This preserves
that subclass conditionally on the source. The quadratic source
above uses additional primes. No PSPACE claim for binary affine
tables or for a single odd rule follows.

For h = 4, precisely the word 1011 among the eight odd words fails
the longest-run test. Its suffix starts a longer run at offset two.
The mirror's fixed 1 and the +5 orbit 1 → 4 → 2 → 1 both start
inside the code, where F determines the new orbit. For a check
outside the code, the mirror cycle through 5 begins with 1101
and the +5 cycle through 5 begins with 1010. Both select 5 and
send it to 1. The same selection works across the controls because
only positivity and odd branch multipliers enter the parity argument.
It gives no separator for the unchanged classical map.

**Finite check, separate from the proof.** For each b in {1,−1,5}
and h from 3 through 16, enumerating x from 0 to 2^h−1 gave 2^h
distinct words. Counting odd words whose first run ties or beats
all others gave the following totals before reserving code classes.

| h | 4 | 8 | 12 | 16 |
|---|---:|---:|---:|---:|
| Selected words | 7 | 76 | 873 | 10779 |

To reproduce, form the string of h successive parities under T,
split it at zeros, and count it if the first piece is nonempty
and has maximum length. No part of this note is Lean-checked.
