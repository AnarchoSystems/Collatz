# Permanent binary words along ten powers of three

**Conditional paper result.** This uses recent manuscript theorems
listed below. The finite prefix certificate at the end is independent
of them. There is no claim of a proof of Collatz or Lean verification.

Let T halve evens and send odd x to (3x+1)/2. Let b be a binary label
of natural density ρ of ones with b(Tx)=b(x) for all sufficiently
large x. Write d=2−log₂3 and L=√(2d/π)ρ(1−ρ).

## What a counterexample would force

For each nonconstant binary word w of length ten there is a constant
K(w)=K(complement of w)>0 independent of b, such that

    √(log₂ X)/X · #{odd v in [X,2X), 3∤v :
                         (b(3^i v))_{0≤i<10} = w}
        → L K(w)/3.                                                  (1)

For b the reach-one indicator, the density inputs of paper 355 give
0<ρ<1 if Collatz fails. Thus **any one** of the 1022 nonconstant
words occurring o(X/√log X) times along even a subsequence of octaves
suffices for convergence. In particular forbidding any such word
suffices. There is no uniform onset in the least counterexample.
These are conclusions about actual permanent outcomes, not parity
words or a prescription of ten independent random labels.

For the length-three word 011 one gets K(011)=H(2,0)/2 ≥ 1 in the
notation below. This counts failures of the (3,9) implication in
[PR 203](https://github.com/AnarchoSystems/Collatz/pull/203) on
all odd units. It gives no such estimate after filtering by an
early minimum. The (5,7) comparison there has different slope ratios.

## Inputs and notation

Use any fixed finite family z_i=3^h_i x+c_i with nonnegative integer
h_i and integer c_i. In the binary experiment x is Haar on the 2-adic
integers. At time n put A_i=h_i plus the number of odd steps so far.
Counted fusion means equal A and equal endpoint. On a low-bit cell
x=r+2^n u the endpoint is e_i+3^A_i u. Hence fusion on the cell
persists. Each marginal gets a fresh fair parity bit at every step
in the common filtration. The difference of any two counts is a
martingale. Use these inputs:

* [Lean Assurance Lab 355, C1358](https://rstation.ai/problems/collatz/papers/355)
  gives the ordered disagreement limit L H(h,c) for the arms
  y, 3^h y+c with y=3^g t+c₀ and X≤t<2X, under the same normalization
  as (1). Both orientations have this limit. H is the limiting
  expected absolute count gap, at least h. Use also its fixed-pair
  Haar survival bound O(1/√n), equation (2). For any pair here take
  the smaller exponent arm for y and subtract the appropriate multiple
  of its constant. The change to y preserves Haar measure.
* [Leen, Late synchronization and the geometry of Collatz families,
  §4, A strict count-order sector](https://doi.org/10.5281/zenodo.23268753):
  with consecutive strictly ordered gaps p,q the chance of no count
  tie in the next n steps is at most Cpq/n. The proof applies unchanged
  at shifted counts A because the conditional slopes are exactly 3^A.
  Its key estimate is that the product of adjacent gaps killed at a
  tie is a supermartingale: the middle bit alone differing gives a
  product of increments −1, otherwise zero. Leen already gives all
  moments below one for the first triple merger for fixed shifts,
  and fixed-family two-block geometry.
* From a count tie with endpoint difference a, the probability of
  no counted fusion after t further steps is
  O(√((1+log(1+|a|))/(1+t))). This is the uniform pair theorem as
  stated in [paper 13, equation (1)](https://rstation.ai/problems/collatz/papers/13).
  It applies at a stopping time since the common suffix is fresh
  and the tied slopes are identical odd numbers.

I use these as manuscript inputs, without independently verifying the
chain of scalar results. Below I give a dyadic argument for an O(1/n)
three-class bound, then transfer the two-block decomposition to permanent
labels via the ordered pair law. This transfer avoids running a
finite-horizon approximation all the way to an eventual outcome.

## Short route to the order of magnitude

For the order alone, use just the first input and the finite
certificate below. For each desired cut, fix its successful binary
prefix and restrict further to one unit class modulo three. On this
progression x=r+3·2^n t the two surviving endpoints have slopes
3^(A_i+1) and unequal exponents. Both ordered outcomes have positive
leading coefficient by C1358 if 0<ρ<1. The progression consists of
odd units since all samples are odd. This gives the lower bound,
while disagreement of any separated pair gives the upper bound.
Thus the criterion from any one word does not depend on the next
two sections. They give the exact coefficients and their symmetry.

## Quantitative loss of the third class

For any fixed triple write F(n) for the probability of three distinct
counted classes at time n. Let G(n) be the product of the two gaps
in sorted counts, zero at a tie. I claim

    sup_n E G(n) < ∞,              F(n) = O(1/n).                    (2)

Here and below constants may depend on the fixed family. Work on
[m,2m], m≥2. Outside probability O(m^−10), throughout this interval
all gaps are O(√(m log m)) by marginal binomial tails. Also at every
count tie the endpoint difference is bounded by a fixed power of m.
To see this, formally write each endpoint as

    3^A_i x / 2^t + B_i(t).

The correction starts at c_i and updates by B/2 or (3B+1)/2.
Its absolute square root has uniformly bounded expectation since
(1+√3)/(2√2)<1 and the next marginal bit is fair. Markov and a
union bound suffice. At a tie the x terms cancel exactly.

At the first count tie in [m,2m] while still in three classes,
choose a tied pair deterministically. On histories with polynomially
bounded offset, after s more steps, 0≤s≤3m, its conditional expected
absolute count difference is O(log m). Indeed the gap is zero after
fusion, it is O(√(s log m)) except for conditional probability
O(m^−10) by marginal tails, and survival costs O(√(log m/(s+1))).
This applies also with s the time remaining to a fixed deadline.
No conditioning on future good events is needed.

Until that first tie use the killed product estimate. After a tie,
G at the deadline is bounded by the chosen pair's absolute gap
times the full range. The exceptional histories cost O(m^−8) by
the deterministic O(m²) product bound. A merger by m makes G zero
forever. Thus for any m≤u≤2m,

    E G(u) ≤ E G(m) + C √m (log m)^(3/2) F(m) + O(m^−8).

Also, to survive to 4m either there was no tie from m to 2m, or
a tied pair had to survive at least 2m additional steps. Hence

    F(4m) ≤ C E G(m)/m + C F(m) √(log m/m) + O(m^−10).

First use the fixed-pair bound F(m)=O(m^−1/2). Dyadic summation
gives E G(m)=O((log m)^(5/2)), then F(m)=O((log m)^(5/2)/m)
by monotonicity. Substituting this back gives summable dyadic
increments of E G, proving (2) by the second inequality again.
For a fixed family the chance of more than two counted classes is
therefore O(1/n) by taking triples of representatives.

## From counted classes to permanent labels

For a fixed pair put D=A_j−A_i. We also have

    0 ≤ H_ij − E|D(n)| = O(log n/√n),                               (3)

where H_ij is the capacity H for the pair. Indeed on [m,2m] stop
the gap at its first zero. The stopped absolute gap has unchanged
expectation by the unit jump bound and optional stopping. After that
zero, the same tie estimate as above bounds the increase by
O(log m) times the probability of nonfusion at m, plus O(m^−9).
Sum dyadically. This proof includes a possible initial tie at m.

Fix a nonconstant pattern w on the family. For each binary prefix of
length n giving exactly two counted classes with partition {w=0,w=1},
take one representative of each class and compute their pair capacity
on the remaining suffix. Sum with prefix weights 2^−n to get K_n(w).
This is independent of orientation. For any pair the average of its
suffix capacities equals its initial capacity, by passing to the limit
in a finite conditional sum. Thus K_n is nondecreasing (previous cuts
can only persist or fuse, and fusion has zero capacity). It is bounded
by the capacity of any pair separated by the cut.

In fact the total residual suffix capacity for a pair on prefixes with
more than two classes is O(log n/√n). Each suffix capacity is at least
the present absolute gap by Jensen. The average excess is (3), and on
those prefixes the present absolute gap contributes O(√(log n/n))
by (2) and marginal binomial tails. This also bounds K−K_n for the
limit K of a given cut, using any separated pair.

Now specialize x=3^g t+c₀ with t in [X,2X). At fixed n the binary
prefix cells have weights 2^−n. In each, writing t=2^n u+r, the
endpoints are affine arms of u with slopes 3^(g+A_i). All finitely
many initial iterates grow to infinity with X, so labels are preserved.
The u interval is an octave up to bounded endpoint changes, and its
logarithm differs by O_n(1) from log X. Apply C1358 separately on
each cell. One class contributes nothing to a nonconstant pattern.
Two classes contribute precisely L K_n in total. For more classes
bound by disagreement of a fixed separated pair, costing at most
L times the residual capacity in the limit superior. Sending n to
infinity gives limit L K(w), with no uniformity assumption on C1358.
This works for any fixed finite family; positivity is a separate issue.

For the powers family take g=1 and c₀=1,2 to count units, rescaling
the octave. Removing even units halves the coefficient since the
labels at 2v and v agree eventually. This proves the factor 1/3.
For three arms the capacities of cuts separating i,j sum to H_ij
by the residual estimate. Thus the cut isolating the first arm has
weight (H_01+H_02−H_12)/2. Here H_01=H_12=H(1,0) by Haar invariance
under multiplication by three, giving the asserted H(2,0)/2.

## A finite positivity certificate

It suffices to find one low-bit prefix for each unordered cut with
two counted classes and unequal counts between them. The suffix
capacity is then at least one, so even K ≥ 2^(−115) will follow.
At an integer sample x, equality of both endpoint and shifted count
after n steps persists throughout x modulo 2^n by the affine formula.
Only this finite fact is tested. For example x=29 at time five gives
(endpoint,count) pairs (26,3),(74,4),(74,4) for the first three arms.

The integers below encode samples compactly via a binary linear
recurrence. Its distribution is irrelevant. The Python 3 replay
uses exact integers for every trajectory. Bit i of a cut is one
when arm i is outside the class of arm zero.

```python
def step(z):
    z^=(z<<13)%(1<<64)
    z^=z>>7
    return z^((z<<17)%(1<<64))
def apply(M,z):
    y=0
    while z:
        j=(z&-z).bit_length()-1
        y^=M[j]
        z^=1<<j
    return y
powers=[[step(1<<j) for j in range(64)]]
for _ in range(30):
    M=powers[-1]
    powers.append([apply(M,z) for z in M])
def check(t):
    z=6789
    for j,M in enumerate(powers):
        if (2*t+1)>>j&1:z=apply(M,z)
    x=(z<<64)|step(z)|1
    v=[x*3**i for i in range(10)]
    a=list(range(10))
    for n in range(1,116):
        for i,y in enumerate(v):
            a[i]+=y%2
            v[i]=(3*y+1)//2 if y%2 else y//2
        pairs=list(zip(a,v))
        if len(set(pairs))==2 and len(set(a))==2:
            return sum(1<<i for i,p in enumerate(pairs) if p!=pairs[0])
    return 0
samples=[
    7897,2534,8801,17615,11,1443,4606,267,244288,21933,
    28277,5902,5550,19133,14451,905,14102,90686,32086,39316,
    690416,19518,97797,14286,155046,7628,151544,256,30589,1273,
    49404,5883,33846,71589,53504,1059,720642,65300,10658,78002,
    228004,31940,162304,19125,69337,76789,37579,1978,281291,139394,
    75824,5162,333347,184049,652146,10859,24524,56662,37381,8298,
    240432,244384,46877,4165,123028,343744,149316,164828,3164323,64410,
    66506,2754,13954,394864,6325363,159620,391931,116151,100952,142244,
    1514130,231042,1114875,4531,1777924,48360,269489,29314,124936,1630393,
    1051661,89810,324027,57490,327538,1011,171,33801,9974,142348,
    589041,5889,48971,337,250041,459914,727188,598497,222484,319708,
    143922,14848,711936,40400,68311,13089,268210,42890,194278,22449,
    12372,22311,12249,279366,88515,1287,39837,4253,77079,33592,
    1131115,21026,1275288,82966,599299,52717,596362,316774,918057,105553,
    1216267,21094,723217,3721,1527544,413522,4610005,2283274,22271181,723764,
    677644,16125,1017408,276431,279548,762247,4325553,202346,240508,119023,
    236958,653509,981314,955514,6068250,47640,5143911,140666,784715,500452,
    932841,702133,29135591,1350609,1058007,23296,5996613,2103130,3304905,962442,
    7333238,2197233,6171826,313707,1701561,1174675,3336364,304748,766179,310115,
    99458,841,172226,101609,631661,141539,638640,32902,2237434,102824,
    1998483,835274,314018,25710,234471,569686,30688,151429,2860558,1180076,
    995111,171993,6936660,3232447,782474,215650,2518691,892255,27817,446484,
    5393603,93318,128586,12362,17335,47100,162502,401660,4421905,76030,
    170736,135425,42601,951596,821724,262583,3639111,670502,201196,2358,
    880009,892253,335017,67587,1252981,1334175,690510,617,558620,2925,
    413936,10024,8170,82643,143274,4741,119542,440108,215788,16678,
    85618,261561,251828,23547,406470,394324,498975,49300,188935,55660,
    94729,2558,2420029,25453,3976801,744752,108292,789434,1237377,53893,
    2732452,629255,630587,376072,44467,72953,1172302,35168,1281703,18109,
    183163,625561,419950,156437,1043252,8069,1347023,4898172,2525365,282961,
    1438552,4408864,706628,4747,1019700,427176,493421,45527,1548646,146709,
    584994,135602,20306,241497,1502599,22242,136554,285733,90104,3966,
    42844,84754,315541,381523,1763675,142071,157059,324755,3265048,1919806,
    11926236,153727,1567174,139990,581635,153259,3084538,280268,1467422,93500,
    7376638,926272,436981,51219,331785,11538990,4415343,25215,1034983,226289,
    50954,74523,42664,77622,151671,690937,1182954,635580,18583,160852,
    2984449,659613,6564871,481140,4348601,193813,225895,34061,2279959,19406,
    294170,99900,732330,192161,562282,86909,476051,9876,2015478,213842,
    431022,100599,485762,1449,11966,30968,530244,6607,597185,31538,
    74495,3673,234325,72265,508925,32903,107028,170619,101077,2946,
    1245828,59711,367705,94396,989579,140535,448937,19,169164,24997,
    2817440,213452,652598,15142,94137,1089,38994,350273,509608,115120,
    1024340,43211,32244,25226,383554,95959,2723959,1015069,1013853,14492,
    420535,7243,591797,388970,587865,125861,3583999,7787,1932176,2501,
    535004,7055,3410414,7199,1359446,127506,5233,714,62086,65261,
    3518,16224,136160,8006,27493,809,315856,153923,190893,52397,
    75774,5471,187752,937,15306,361961,63852,32676,114222,177739,
    9164,13350,602762,340621,739469,6413,102085,105425,12071,2420,
    30078,2117,40259,5839,528570,1641,83488,1200,24540,60300,
    84114,5414,20354,18890,44065,5460,4810,5968,6217,8235,
    16329,26419,6650,482,4219,5479,10546,3440,5052,469,
    824,
]
print({check(t) for t in samples} == set(range(2,1024,2)))
```
