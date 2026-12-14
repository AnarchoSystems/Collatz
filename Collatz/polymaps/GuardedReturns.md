# Guarded returns and the linear cost bound

**Paper result.** For deterministic residue tables the obstruction to
a uniform linear bound has a finite witness. It is a return of a
rational tag **together with an odd-modulus residue**. A witness
gives quadratic total payload length on finite runs. The proof of
the converse uses the representative estimate below, stated as a
separate hypothesis and supplied with an elementary proof for fixed
support size. No decision procedure for the absence of returns is
assumed.

## The path statistic

Each positive odd x chooses a pair (a,b) by its residue modulo M.
Assume a positive odd, b signed odd and ax+b positive throughout the
chosen class. The next state is the odd part of ax+b. Count this as
one jump with division exponent e=ν₂(ax+b)≥1.

Fix a finite nonempty set T of rational tags, a common positive
denominator D and a finite set S of primes. On a path of H≥1 jumps
choose any subset of source positions i<H and one tag s_i in T at
each, with positive integer payload

    u_i = D(x_i−s_i).

Require every ratio of two selected payloads to have all its prime
factors in S, allowing negative exponents. Thus a common outside
cofactor is free. Let P_i be the product of multipliers before i
and F_i the sum of division exponents before i. An exact class
consists of samples with the same value of 2^F_i u_i/P_i.

The linear property means there exists C, depending only on the
fixed data, such that every allowed path and sample choice satisfies

    Σ log₂(2u_i) ≤ C (H+log₂(2x₀)).                            (1)

## Witness test

Write M=2^v m with m odd and k=max(1,v). A rational is called odd
if its reduced numerator and denominator are odd, with either
sign allowed. Its residue modulo 2^k uses the inverse of its
denominator. Use pairs (z,c) where z is an odd rational and c is
a residue modulo m. No congruence between z and c is required.

1. Choose the table entry by z modulo 2^v and c modulo m, using
   the Chinese remainder theorem. When v=0 just use c.
2. If az+b=0 end this search path. Otherwise take e=ν₂(az+b)
   and update

       z'=(az+b)/2^e,       c'=(ac+b)·2^(−e) mod m.

   The second update is vacuous for m=1.
3. A witness is a nonempty return to the same pair starting at
   some z=s in T. Require A/2^E supported on S, with A the product
   of multipliers and E the sum of division exponents in the word.

Since A is odd and E>0, the support test requires 2 and every
prime of A in S. The quotient cannot equal one. This is a finite
certificate once the word is given. Iterating from the finitely
many candidate pairs in parallel semidecides witness existence.
There need not be a known length bound for this search.

**Dichotomy.** Property (1) holds exactly when no witness exists.
With a witness there are paths with H and log₂ x₀ both of order N
and total sample length of order N², for arbitrarily large N.
These orders exhaust the worst-case alternatives when one budgets
H+log₂(2x₀), since each state can gain only a bounded number of
bits per jump.

## Necessity of a witness for failure

**Representative hypothesis.** The sum of the maximum log₂(2u_i)
per exact class is at most C₀(H+log₂(2x₀)) for all these paths.
This is the fixed-support part of
[#124](https://github.com/AnarchoSystems/Collatz/pull/124).
A proof for use here is given below.

Suppose an exact class has more than

    |T| m + k + ν₂(D)

members. Discard its last k+ν₂(D) members temporarily. Among the
remaining ones choose i<j with the same tag s and the same actual
residue c modulo m. Let l be the final member of the original
class. Between i and l set

    z_h = x_h − (u_l/D) · 2^(F_l−F_h) · P_h/P_l.

At members of the class this equals their assigned tag. At every
step of the interval the z values follow the same affine equations
as the integers, with the same chosen coefficients and exponents.
For i≤h≤j, the difference x_h−z_h has binary valuation at least
l−j−ν₂(D)≥k, since all multipliers are odd. Thus each z_h is
odd and has the correct low binary bits. The successor z_(h+1)
being odd forces the actual exponent e_h to be the exact valuation
of a_h z_h+b_h for h<j. Taking the actual residues modulo m gives
the remaining update of the witness test.

The return from i to j therefore respects every guard. Its ratio
is u_j/u_i by equality of the exact classes, hence supported on S.
Without a witness every class has at most the displayed number of
members. Multiplying the representative estimate by this bound
proves (1). In particular intermediate growth of class sizes
cannot evade the finite witness.

## Lifting through every guard

Take a witness of length h and repeat its formal steps N times.
Choose a positive integer start with

    x₀ ≡ s mod 2^(NE+k),       x₀ ≡ c mod m.

The combined modulus is L=m·2^(NE+k). Take a representative in
[L,2L), for sufficiently large N that x₀>s. The low bits force
oddness. In particular log₂ x₀=NE+O(1). This size is a deliberate
choice of representative, not a lower bound on every solution
of the congruences.

Induct along the repeated word. At step i, with cumulative
division count F_i, the difference x_i−z_i is divisible in the
binary sense by 2^(NE+k−F_i), and the actual residue modulo m is
c_i. Thus the proper branch is selected. If its exponent is e,
the difference of the two affine numerators is divisible by at
least 2^(e+k). The rational numerator has valuation exactly e.
So does the integer numerator, and the next integer is positive
by the table assumption. Subtracting the updates preserves the
stated binary precision and division modulo m gives c_(i+1).
This checks every intermediate guard, including the last step.

Sample the starts of the N copies with the same tag s. Then

    H=Nh,     u_(jh)=u₀ (A/2^E)^j,       0≤j<N,
    log₂ u_(jh) = (N−j)E + j log₂ A + O(1).

All payloads are positive integers and their ratios have the
required support. Summing gives (E+log₂ A)N²/2+O(N) bits,
whereas the right side of (1) is only O(N) for any fixed C.
Even if A=1 the initial binary precision pays for a quadratic
sum. Growth of the real payload is unnecessary. The same
construction works from a negative odd rational tag.

## A self-contained proof of the representative hypothesis

Choose one maximum-length representative per class. Write r=|S|,
let 2^a bound every multiplier plus the magnitude of its translation,
and take 2^b ≥ D+max_(s in T)|Ds| with a,b positive integers.
Use the increasing cost coordinate

    L_i=F_i+(a+2b+3)i,       n_i=floor(log₂ u_i).

Here a,b denote bounds only within this proof. Multiplying the
step inequalities gives F_H≤aH+log₂ x₀. Since u_i≤2^b x_i and
x_i≤2^b u_i, at retained positions i<j,

    n_i≤b+log₂ x₀+L_i,       n_j≤n_i+L_j−L_i.

Put f=F_j−F_i and p=P_j/P_i. The nonzero integer
2^f u_j−p u_i has magnitude below 2^(L_j−L_i). Indeed composing
the affine equations gives 2^f x_j=p x_i+C with
|C|≤2^(a(j−i)+f), by summing the earlier distinct powers of two
times the translated suffix products. Clearing tags adds the
two terms pDs_i and −2^f Ds_j to DC. Consequently the log₂ of
the payload gcd is at most L_j−L_i.

Each payload is the product of a common outside cofactor and r
prime powers. Assign it to one of these r+1 positions whose factor
has log₂ at least n_i/(r+1). For two successive representatives
i,j assigned to one position the smaller factor divides both
payloads. Hence min(n_i,n_j)≤(r+1)(L_j−L_i). The increase bound
gives n_j≤(r+2)(L_j−L_i) regardless of which endpoint is smaller.
Within each list charge the first entry separately and telescope
the remaining costs. Sum over the r+1 lists and add at most 2H
for rounding to log₂(2u_i). This proves the hypothesis, with
quadratic dependence on r+1 sufficient here.

## Controls and separating examples

For a single rule take M=1 and S={2,3} in the following table.
Only the rational tag needs tracking. The displayed multiplier
is for the payload over one return, not for the tag itself.

| Odd numerator | Tag | Rational odd trajectory | Payload multiplier |
|---|---:|---|---:|
| 3x+1 | 1 | 1 → 1 | 3/4 |
| 3x+1 | 5 | 5 → 1 → 1 | no return to 5 |
| 3x−1 | 5 | 5 → 7 → 5 | 9/8 |
| 3x−1 | 17 | 17 → 25 → 37 → 55 → 41 → 61 → 91 → 17 | 2187/2048 |
| 3x+5 | 5 | 5 → 5 | 3/4 |
| 3x+1 | 1/5 | 1/5 → 1/5 | 3/8 |

Thus for the singleton tag 5 property (1) holds for the ordinary
rule and fails for both controls. The separating step is the
actual rational return test. In the mirror examples the small
integer cycles themselves have zero difference from the chosen
tag at its phase, which is not an allowed payload. Their words
are witnesses because large positive perturbations follow them
for arbitrarily many laps. This distinction also applies to the
ordinary fixed point 1.

The last row illustrates the difference from the absolute
prime-support condition of [#66](https://github.com/AnarchoSystems/Collatz/issues/66)
and [#67](https://github.com/AnarchoSystems/Collatz/pull/67).
For integer x the numerator of x−1/5 is coprime to 5, so the
reduced difference always has denominator 5. Such differences
cannot themselves be {2,3}-units. The denominator disappears
from their ratios. No requirement that the primes of the tag
denominator belong to S is justified here.

**A formal return blocked by the odd modulus.** Set M=3, T={1}
and S={2,3,5}. On residue 0 use 3x+1 and elsewhere use 5x+15.
The first branch sends the formal tag 1 to 1 after two divisions.
But from c=0 the new residue is 1. From any nonzero c the second
branch keeps the residue nonzero, because 3 divides 15 and does
not divide 5 or 2. That branch takes the rational phase 1 to 5
and fixes 5. There is no return of a pair starting at tag 1.
Thus (1) holds, despite the unguarded formal word.

**A witness missed by following the integer tag.** Change only
the residue-zero numerator to x+3. Then (1,0) returns to itself
after two divisions, although the integer 1 uses the other branch
and goes to 5 forever. Explicit starts 1+2·4^(N+1) are multiples
of three. Each of the next N jumps replaces the exponent of four
by its predecessor, ending at 9. This also illustrates why the
odd residue must be carried independently of the rational phase.

**A binary guard.** For M=4 put 5x+15 on residue 1 and 3x+1 on
residue 3. With the same tag and support, the rational phase 1
must choose the first branch and stays at 5 after one step.
The other branch's formal fixed tag 1 cannot give a witness.

## What this classifies

* **Finite paths.** The quadratic examples use a family of starts.
  They need not be prefixes of one infinite path. For example
  with x+3 on residue zero the possible starting precisions grow
  without bound.
* **Cycles.** For a power-of-two modulus, a positive odd integer
  singleton tag and S containing 2 and the primes of all multipliers,
  failure of (1) is equivalent to pure periodicity of that tag.
  Indeed the residue c is trivial and the rational update agrees
  exactly with the integer orbit. In particular absence of
  nontrivial ordinary positive cycles is equivalent to (1) for
  **each** positive odd singleton tag greater than 1 with S={2,3}.
  The constants may depend on the tag. This reformulation supplies
  no uniform proof of the required bounds. For general M the
  modulus-three examples show why integer periodicity alone is
  insufficient. A fixed integer lap repeated indefinitely has
  bounded payload sizes and itself gives only a linear sum.
* **Escape.** In the no-witness case, along a fixed escaping
  trajectory the allowed sample positions have density zero
  for any infinite consistent sampling. Their payload sizes tend
  to infinity, but (1) bounds their cumulative length linearly.
  Witnesses do not imply escape. Each fixed exact class loses
  binary valuation at every return, so one class cannot repeat
  indefinitely from a fixed start. No conclusion about general
  escape follows from the cycle reformulation.

## Formal scope

[GuardedReturns.lean](GuardedReturns.lean) checks finite arithmetic
of the lifting step. The rational dynamics, extraction of a return,
Chinese remainder construction, cost estimates and classification
are paper proofs. There are no imports from pending contributions.
