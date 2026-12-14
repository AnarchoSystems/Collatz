# Four bits for a wider cycle range

[Issue 31](https://github.com/AnarchoSystems/Collatz/issues/31) asks how
to encode shortcut trajectories in [m, 16m/5]. The label of a position
is the number of earlier even steps in its 65-step block modulo four.
A short return to the region of parity ambiguity must change this label.

## Checked results

[FourLabels.lean](../optional/sieve/Sieve/FourLabels.lean) imports
Collatz.Frequency. Its namespace is `Collatz.Range.FourLabels`.
Here t counts shortcut steps, including halvings.

* **Finite stays.** If m ≥ 65536 and m ≤ 2^(65q), at most
  22001 · 16^q distinct positive integers stay inside [m,16m/5]
  from time 0 through time 65q inclusive (`population`).
  The estimate allows different orbits. On escape it bounds starts
  of such stays and says nothing about escaping through wider ranges.
* **Cycles.** The same bound holds for the least period t of a cycle
  confined to this interval (`period`). In particular t^16 < m
  when m > 2^19760 (`sparse`). These results are unconditional.
* **With an external logarithm bound.** Under
  [Range.LogBound](Ratio.lean), `cycle_exclusion` rules out such a
  cycle for m > 2^19760. This threshold is enormous.
  Under the additional finite hypothesis `FiniteGap`, `cycle_bound`
  lowers it to m > 2^41. The integer check below supports that
  hypothesis outside Lean. Neither theorem uses a descent record.

## Exact decoding

The [one-bit code](RANGE.md#one-bit-per-65-steps) assumes a narrower
range and excludes any short return. Here the initial bin is
⌊10000x/m⌋ − 10000, from 0 to 22000. Two starts in a bin are less
than m apart and have ratio at most 10001/10000 in either direction.
Equal parities preserve this ratio bound. At the first disagreement,
the even input is at least 2m and the odd input is at most 32m/15,
by the constraints on their images. Both therefore lie in

    H = [20000m/10001, 320032m/150000].

For a return x → y to H at distance 1 ≤ s ≤ 64 with a odd steps,
the affine identity and `Capacity.charge` give

    0 ≤ C = 2^s y − 3^a x,       3m C ≤ a · 2^s y.

Since 3000 · 64 ≤ 3m, we have 2999 · 2^s y ≤ 3000 · 3^a x.
Combining with the endpoints of H gives 1000 · 3^a ≤ 1067 · 2^s
and 1000 · 2^s ≤ 1068 · 3^a. For each s, Lean checks that exponents
below or above ⌊(41s+3)/65⌋ violate one of these inequalities. It
also checks the remaining candidate. In particular (11,7) fails
because 2187000 > 1067 · 2048. The only possible pairs are

    (8,5), (19,12), (27,17), (38,24), (46,29), (57,36).

Their even counts modulo four are 3, 3, 2, 2, 1, 1. Thus two visits
to H in a block always have different labels (`distinct`).
Mark a label if an odd input visits H there. A first disagreement has
the same label on both paths because the earlier parities agree.
The odd path marks it and the even path cannot mark it elsewhere.
Hence four bits recover each parity block given the bin and previous
blocks. The recovered 65q parities determine the start modulo 2^(65q)
by `Factors.divides`. This is injective within the bin.

## Where the cycle threshold comes from

Take the least q with m ≤ 2^(65q) and set Q = 22001 · 16^q.
For q ≥ 305,

    t^16 ≤ Q^16 < 2^(240+64q) ≤ 2^(65(q−1)) < m.

[Range.finite_min and Range.tall_min](Frequency.lean) assume a
positive return above a floor m ≥ 65536. The former gives m ≤ 2^65
through period 2000000. Above that, the latter gives m ≤ t^16 using
`Range.LogBound`. The external estimate asks for
2^t ≤ t^15 d whenever t > 1856 and 3^a + d = 2^t with d positive.
The [two-logarithm discussion](RANGE.md#the-range-exceeds-3005-times-the-minimum)
explains the external input.

### Finite bridge, paper proof with integer computation

For 0 ≤ q ≤ 304, 0 < t ≤ Q and 3^h + d = 2^t with d positive,
`FiniteGap` asks for

    t · 2^t ≤ 3 max(2^41, 2^(65 max(q−1,0))) d.

The positive correction on a cycle forces h/t below log 2 / log 3.
Bracket this ratio by a/b < c/d' with determinant one and b+d' > Q.
An intermediate rational of denominator t would have
t = b(ct−d'h) + d'(bh−at) ≥ b+d'. Thus h/t ≤ a/b.
For P/R ≤ log 2 − (a/b)log 3 positive, exp(z) ≥ 1+z gives
d/2^t ≥ tP/(R+tP). It suffices to check that
⌊(R+QP)/(3P)⌋ is strictly below the displayed maximum.

The following Python check passed for all 305 widths. L(3) and L(5)
approximate D log 2 and D log(3/2) from below by the series for twice
the inverse hyperbolic tangent. Each rounding costs less than one unit.
The omitted tail costs at most 2D/(2001 · 3^2001 · (1−1/9)) < 1.
The code uses d for the upper Farey denominator d'.

```python
# Integer enclosure: 2 atanh(1/d); each term error < 1 unit and tail < 1 unit.
D=1<<3000
def L(d):
 return sum((2*D)//((2*j+1)*d**(2*j+1)) for j in range(1000))
A=L(3);B=L(5)
# alpha = log(2)/log(3), with log(3)=log(2)+log(3/2)
l,u=A,A+1001
v,w=B,B+1001
# lower l/(l+w), upper u/(u+v)
def bracket(Q):
 a,b,c,d=0,1,1,1
 while b+d<=Q:
  if (a+c)*(l+w)<l*(b+d):a,b=a+c,b+d
  elif (a+c)*(u+v)>u*(b+d):c,d=a+c,b+d
  else:raise AssertionError
 assert c*b-a*d==1 and max(b,d)<=Q<b+d
 return a,b,c,d
def bound(q):
 Q=22001*16**q
 a,b,c,d=bracket(Q)
 # theta = log2-(a/b)log3 >= ((b-a)l-a*w)/(bD) = P/R
 # gap for t steps >= t P/R, 1-exp(-t P/R) >= tP/(R+tP)
 # implies 3m<= R/P+t
 P=(b-a)*l-a*w; R=b*D
 assert P>0
 U=(R+Q*P)//(3*P)
 if q==1: assert U==1560511101973
 return U
for q in range(305):
 U=bound(q)
 assert U < max(2**41,2**(65*max(q-1,0)))
```

## Controls and limitations

These checks are outside Lean. On the mirror, C is nonpositive.
Each odd multiplier divided by 3/2 is at least 1−1/(3m), so
(2999/3000) · 3^a x ≤ 2^s y ≤ 3^a x. Comparing H endpoints in
these inequalities for 1 ≤ s ≤ 64 and 0 ≤ a ≤ s gives the same
six pairs. However, the ratio of unequal odd inputs expands under
the negative correction, the odd upper endpoint needs adjustment,
and the cycle comparison with log 2 / log 3 reverses. The cycles
through 5 and 17 lie below the size threshold, as does ordinary 1.

For positive odd translation b the ratio argument survives. Replacing
C by bC in the charge works at m ≥ 65536b. Thus the coding bound
also applies to such translated cycles in the strip. The cycle charge
now gives 3md ≤ bt · 2^t, so the factor b survives even with the
same logarithm bound.

For a concrete primitive control, take t = 485, a = 306, and bits
pᵢ = ⌊(i+1)a/t⌋ − ⌊ia/t⌋. Starting with C = 0, replace C by
3C + 2^i for each odd bit in increasing index order. Divide C and
2^t − 3^a by their gcd to obtain the start and b respectively.
Direct integer iteration reproduced all bits and returned to the
start. The translation had 476 bits, ⌊m/b⌋ = 72058 and M/m < 3.
The same construction at (1539,971) and (24727,15601) gave
⌊m/b⌋ = 238670 and 206178386 respectively, both with M/m < 3.
So even very large normalized minima permit narrow translated cycles.

All 16 masks occur in one bin for a single block, for each b in
{1,−1,5,47}. The following integer search lifts the earlier parity
prefix by adding either zero or 2^i to its start. It checks every
returned trajectory and mask again from the final start. This is
a lower bound on the number of parity words in one bin, with no
claim of independent choices across consecutive blocks.

```python
def starts(b):
 m=1<<90
 lo=(10120*m+9999)//10000
 L=[(lo,lo,0,0)]
 for i in range(65):
  R=[]
  for x,y,a,h in L:
   for z in range(2):
    X=x+(z<<i)
    Y=y+z*3**a
    p=Y%2
    Z=(3*Y+b if p else Y)//2
    if not m<=Z or 5*Z>16*m:continue
    mark=20000*m<=10001*Y and 150000*Y<=320032*m
    R.append((X,Z,a+p,h | (p*mark<<((i-a)%4))))
  L=R
 valid=[]
 for X,_,_,h in L:
  assert (10000*X)//m==10120
  y=X; mask=0; e=0
  for i in range(65):
   if y%2 and 20000*m<=10001*y and 150000*y<=320032*m: mask |= 1<<(e%4)
   e+=1-y%2
   y=(3*y+b if y%2 else y)//2
   assert m<=y and 5*y<=16*m
  assert h==mask
  valid.append(h)
 return len(L),sorted(valid)
for b in (1,-1,5,47):print(b,starts(b))
```

The remaining question is whether information across blocks can
control trajectories leaving the strip. An unrestricted cycle can
have much larger range.
