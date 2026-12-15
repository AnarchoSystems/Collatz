# A polynomial wait for smaller visitors to the −17 shadow

**Paper proof with a finite calculation.** T is the shortcut map.
Take fixed κ,γ>0 with κ<0.05 and κ+γ<0.053. Let t tend to infinity
through multiples of 11 with t≤κ log₂ X. Sample uniformly on

    X ≤ x < 2X,   2^t | x+17,   x ≡ 1 mod 3.                       (1)

Call x clear if

    T^i x ≠ T^s z    for all 0≤i≤t, 1≤z<x, 0≤s≤X^γ.

Then the fraction clear tends to a constant **P>1/2**, independent
of these parameters. For example one can take κ=0.001 and γ=0.051.
The long-clock estimate uses [interval compression](interval-compression.md)
and is ineffective. For κ+γ<0.05 the proof can be made elementary
as detailed below. There is no assumption on eventual outcomes.

In particular the four drops of [PR 210](https://github.com/AnarchoSystems/Collatz/pull/210)
below x/3 on 3x,5x,7x,243x coexist with a polynomial wait for **any**
smaller start to reach the observed path. This tests the unequal-clock
obstruction of [TERNARY](../../obstructions/ternary/TERNARY.md) on units,
without specifying a deep ternary class. Compare [Weaver 178](https://rstation.ai/problems/collatz/papers/178)
on first meetings and [meeting atoms](meeting-atoms.md) on the
inverse-gain method. The proof here uses the actual negative cycle,
a union on a single ternary variable and a bound on late visitors.

## 1. Mirror arithmetic

Write M for the mirror shortcut with odd step (3u−1)/2. Put a=7t/11.
On (1) the endpoint is y=3^a(x+17)/2^t−17 since the mirror lap
from 17 has length 11 and seven odds. It suffices to bound meetings
at y, extending an earlier meeting by ≤t steps. Conversely a meeting
at y suffices if its incoming clock fits.

We need the following inequality for M^s u=17 with b≤a odd inputs,

    17 ≤ u ≤ 17·2^(s−t) 3^(a−b).                                   (2)

For the lower bound the odd starts below 17 all reach 1 or 5, and
even starts halve. For the upper bound put d=a−b. It is equivalent to

    3^d ∏(3−1/v) ≥ 2^t

over the b odd inputs v. Split at the first odd state z<51,
including the terminal 17 as an option. Let l count preceding odd
inputs, all with factor ≥152/51. Let e,h be the steps and odds from
z to the first 17. Further laps cancel. It is enough that

    3^d (152/51)^l 17·2^e ≥ z·2048^((h+l+d)/7).

Reduce d,l separately modulo seven, since both bases to power seven
exceed 2048. For 3|z we must have l=0 since all states after an
odd mirror step are units. The following finite checks use integers.
Here trace(u) iterates M until first reaching 1,5 or 17 and returns
the endpoint, step count and odd count. The other two cycles never
reach 17. A replay for both sections is below.

## 2. Cutting the incoming path

A reverse word at root Y uses E(Y)=2Y or O(Y)=(2Y−1)/3 when legal.
A word of length j with b odd inversions has gain g=3^b/2^j,
one legality class mod 3^b and ancestor

    (Y−C)/g,       C=Σ_{odd inversions i} g_i/3,                     (3)

with prefix gains g_i. This follows by composition, each new O
fixing one more ternary digit. At positive integer roots all legal
words give positive paths. At −17 they give negatives of genuine
mirror ancestors.

Any incoming word at y with b≤a is legal at −17 too, since
y≡−17 mod 3^a. Its source is 2^(s−t)3^(a−b)(x+17)−u with u as
in (2), hence at least x. For a longer odd count stop reading
backwards **just at odd inversion a**. By (2) its length is t+r
with r≥0 and its new root is

    V = 2^r(x+17)−u,       17 ≤ u ≤ 17·2^r,     u odd.

Let U_r consist of odd u in that range whose first visit to mirror
17 takes e steps with h odds, h divisible by 7 and e−11h/7=r.
All possible u belong to U_r by deleting final laps. Conversely
each fixed u in U_r works for every large t by appending laps.
In particular U_0={17}. The remaining inverse word is nonempty.

### An all-start bound at prescribed ternary depth

If x≡1 mod 3^D, then every smaller visitor to any observed point
needs **more than D extra odd steps** relative to the observed path,
regardless of its clock. Extend to y as before, preserving the
odd-count difference. Suppose the remaining inverse word has d≤D
odd letters and gain g. The same word is legal at V'=18·2^r−u≥2^r
since V≡V' mod 3^d. Its positive ancestor w satisfies

    z = w + 2^r(x−1)/g.

Thus g>2^r and 1≤w<18. The following finite check with trace from
§4 rules this out. Once at 1 with gain ≤1/2, even the odd step
to 2 stays below gain one and each full lap contracts.

```python
for w in range(1,18):
    v,j,d = w,0,0
    while True:
        j += 1
        assert j < 200
        if v%2:
            v = 3*v+1
            d += 1
        v //= 2
        if v == 1 and 2*3**d <= 2**j:
            break
        r = 0
        while 3**d > 2**(j+r):
            u = 18*2**r-v
            if u >= 17 and u%2:
                end,e,h = trace(u)
                assert end != 17 or h%7 or e-11*(h//7) != r
            r += 1
```

## 3. The limiting event

Take ξ ternary Haar conditional on ξ≡1 mod 3. Define P as the
probability that for **no** r≥0 and u in U_r does the root
2^r(ξ+17)−u admit a legal finite inverse word of gain >2^r.
For every fixed witness, the corresponding actual V admits the
word for x in its class, and (3) gives a positive source <x for
large X. Its arrival time t+r+j fits. Fixed finite unions converge
in frequency by CRT on (1). Thus limsup of the clear fraction is ≤P.

Here is the reverse inequality. Put N=ceil(log₂(3X)), η=X^(−1/2).
A remaining word giving a smaller source within X^γ+t steps must
have a nonempty prefix of gain >(1−η)2^r. Otherwise (3) costs at
most (X^γ+t)2^r/3 in C, whereas V≥2^r x. Stop at its first such
prefix. For r=0 ignore the empty word throughout. Write j for the
prefix length and w for its positive ancestor.

**Short crossings, b≤N/λ odd inversions**, where λ=log₂3.
A fixed word and u impose one class modulo 3^b on x. The sampling
error in counts is O(1) per class. Set α=1/λ, θ=H₂(α)<0.95
and s=log₂(α/(1−α)). A candidate word has j≤λb−r+1 and
Bernoulli(α) probability 2^(−θj+s(b−αj)). Thus the number of
words at fixed b,r, summed over j by a geometric series, is

    O(2^(θλb) 2^(−(θ+sα)r)).

Since θ+sα=−log₂(1−α)>1 this absorbs |U_r|=O(2^r).
The total discrepancy O(X^θ) is negligible against X/2^t.
Moreover the Haar cost of each class is at most 3·3^(−b).
The resulting sum converges even with the relaxed +1 length
allowance. Hence one can truncate to finitely many b,r,j before
taking limits. At fixed indices the threshold eventually selects
exactly gain >2^r since a nonempty word cannot have gain 2^r.
This bounds the short contribution in limiting proportion by 1−P.

**Remaining crossings, b>N/λ.** We have w≤(x+17)/(1−η)<3X,
and all proper nonempty forward prefix gains on the j-step path
from w are >1, by the first-crossing choice in reverse. For fixed
w,j the gain determines r up to O(1) choices since the crossing
gain is ≤(3/2)2^r. Each determines at most 18 integers x by the
formula for V=T^j w and the range of u.

For j≤N, the number of such w per clock is O(X^θ). Indeed the
first j bits contain ≥αN ones. The binary parity bijection and
the same Bernoulli bound give at most

    O(2^(N−j) 2^(θj−sα(N−j))) = O(2^(θN))

since θ+sα>1. For j>N the first N bits contain at least αN
ones by the forward prefix restriction, giving the same estimate.
This proves the elementary version by summing to X^γ+t.

For the stronger range sum only through 2N this way. For j>2N
the path stays above w through 3n/2 where n is the least even
integer ≥ log₂(ceil(3X)). This fits for large X. Item 3 of
interval compression on [1,ceil(3X)] gives O(X^0.947) choices
of w per clock. Hence the total loss from remaining crossings is

    O(N X^θ + X^(0.947+γ)) = o(X/2^t).

This proves convergence. Only the last improvement uses S-unit
separation.

## 4. Checking P>1/2

An odd u divisible by three contributes nothing since V≡−u mod 3.
For the others, sum over first strict crossing words. Under letters
with odd probability 3/4 the probability of a word is 3^(−b)g².
Its conditional legality mass if compatible is 3·3^(−b). The first
odd inversion must be at an even position for V≡1 and an odd
position for V≡2. The latter, larger probability is 4/5.
Prefix freeness thus bounds the cost per u by (12/5)4^(−r).
For r>11 this gives a total at most (102/5)2^(−11) since for r≥1
there are at most 17·2^(r−1) odd candidates.

For r≤11 take the exact union through nine odd inversions.
It covers 2679 out of 6561 classes. The following computation bounds
the additional mass plus the preceding tail by less than 0.091.
It charges longer crossings through length 64 individually and
all still-live prefixes at 64 by their letter probability times
3·4^(−r). A live prefix has yet to cross. The order of the first
O is tested even for words discarded from the exact union.
Together these bounds give P≥1−2679/6561−0.091>1/2.

```python
from fractions import Fraction as F

def trace(x):
    j = b = 0
    while x not in (1,5,17):
        assert j < 2000
        if x % 2:
            x = 3*x-1
            b += 1
        x //= 2
        j += 1
    return x,j,b

for z in range(1,51,2):
    end,e,h = trace(z)
    if end == 17:
        for d in range(7):
            l = (-h-d) % 7
            if z % 3 or not l:
                assert 3**d * 152**l * 17 * 2**e >= (
                    z * 51**l * 2048**((h+l+d)//7))
assert 152**7 > 2048 * 51**7

def hit(v,h,j,r):
    # h remaining odd inversions, v known modulo 3^h
    if 3**(9-h) > 2**(j+r):
        return True
    if not h or 3**9 <= 2**(j+h+r):
        return False
    return ((v%3 == 2 and hit((2*v-1)//3, h-1, j+1, r))
            or hit(2*v, h, j+1, r))

def extra(r,c):
    live = {0:1}
    cost = F(0)
    for j in range(1,65):
        new = {}
        for b,count in live.items():
            new[b] = new.get(b,0)+count
            if b or c == (2 if j%2 else 1):
                if 3**(b+1) > 2**(j+r):
                    if b >= 9:
                        cost += F(count,3**b)
                else:
                    new[b+1] = new.get(b+1,0)+count
        live = new
    return cost + sum(F(3*count*3**b,4**(64+r))
                      for b,count in live.items())

covered = set()
loss = F(102,5*2**11)
for r in range(12):
    for u in range(17,17*2**r+1,2):
        end,e,h = trace(u)
        if end != 17 or h%7 or e-11*(h//7) != r or u%3 == 0:
            continue
        loss += extra(r,(-u)%3)
        if 3**9 > 2**(9+r):
            for x in range(1,3**9,3):
                if hit(2**r*(x+17)-u,9,0,r):
                    covered.add(x)
assert len(covered) == 2679 and loss < F(91,1000)
```

## 5. Relation to actual counterexamples

Separately, assume the permanent-label argument of PR 210 and its
external inputs. For √(log X) = o(t) and t=o(log X), the limiting
fraction in (1) **both** clear and missing 1 while the four multiples
reach 1 is

    P (1−ρ)ρ⁴,

where ρ is the reach-one density. Indeed every fixed finite union
in §3 is decided on a fixed ternary modulus, and the proof in PR 210
applies on each such class (its Q can be any fixed odd integer).
Approximate the clear event by the complement of such a union. The
symmetric difference is arbitrarily small in limiting proportion
by the convergence just proved. Thus if Collatz fails the product
is positive. As in PR 210, a diagonal argument then gives at least
half this product for t=11 floor(δ log₂ X / 11) for every sufficiently
small fixed δ>0, with any fixed γ<0.053 positive.

The unconditional waiting result itself allows all starts eventually
to reach 1. Even a very long delay in seeing a smaller visitor cannot
establish escape or exclude a cycle. The signs in §1 matter: the
negative cycle controls the positive inverse classes by reflection.
For the mirror on positive inputs the same residue no longer shadows
this lap. For +5 the reversed correction and the mirror partner
would change, so the certificate is specific to +1.
