# A single band of directed Collatz tests suffices at all larger scales, up to a power exceptional fraction

**Paper argument.** Write T(2x)=x, T(2x+1)=3x+2. Use a graph on
positive integers with ordinary edges x ↔ T(x) and selected arrows

    A(s)=81s+2  →  B(s)=729s+20.                                    (1)

An arrow stands for the proposed implication that if its tail reaches
1 then its head reaches 1. Its truth is **not** assumed. A directed
path certifies that a true-to-false change costs a failed implication
on that path. The path can be checked without knowing any colors.

## Result

There are absolute C>1 and c>0. For every sufficiently large integer M,
use only the arrows with

    M ≤ s ≤ M^C,     128 divides s.

Even if an arbitrary set of at most V^(1/2) of these arrows in **each**
dyadic octave [V,2V) is deleted, the following hold.

1. One strongly connected component contains all integers through M^c.
2. In **every** octave [X,2X), X≥M, at most O(X M^(−c)) integers
   are outside that same component. Each included integer apart from
   this exception budget has paths to and from 1 of length
   O(log X + M^C), using O(M^C) arrows. The small integers in part 1
   have such paths of length O(M^C).
3. Consequently, except for O(X M^(−c)) parameters t per such octave,
   a failure at t implies a failure on a list of O(M^C) surviving
   arrows in the band. The list is obtainable by finite graph search.
   In particular M may tend to infinity arbitrarily slowly with X.

Here and below C can be increased and c decreased. Part 1 uses the
uniform inverse block input below. Without it, part 2 holds with a
common hub in place of 1, dropping the small-integer assertion, and
part 3 still follows, both for X≥4M². Indeed join A(t) to B(t) through the hub.
Each arm is injective into a bounded number of octaves at heights ≥X.
An alternative finite search without any implied constants tries paths
of length at most (log X + M^C)^2 for both arms together. Ordinary
reverse edges have finite branching.

[Lean Assurance Lab 345](https://rstation.ai/problems/collatz/papers/345)
gets a logarithmic path length and a power saving in X for rank X^β
at fixed β. The trade here is a longer path for a uniform error in
the rank alone, with a lower cutoff on all charges. For example a
sufficiently large **fixed** band gives certificates outside any
prescribed positive exceptional fraction simultaneously at all larger
scales. This does not handle every parameter. Section 6 also constructs a computable universal set of only
O(log² X) ranks through X. The graph argument
uses [paper 348](https://rstation.ai/problems/collatz/papers/348)
at two resolutions, but routes paths instead of comparing one coloring.
For the transfer to unbounded X we use a signed estimate from
[Younso §4.1 (8)](https://hexagonmath.org/pdf/2612.01860v1#page=4).
These are recent manuscript inputs, not Lean certificates.

## 1. Local paths before any coloring is chosen

Logs are binary. For a large dyadic W consider r in [W,2W) and
−3≤j≤2 integral. Outside O(W^(1−a)) choices, for some absolute a>0,
there are paths **both ways** between r and 3r+j of length O(log W),
using surviving arrows with ranks in [W^(1/2),W²]. Here this whole
rank interval is assumed inside the band.

We specify the steering input from [345, § on paying for a replacement](https://rstation.ai/problems/collatz/papers/345)
and [225, Charging just one direction](https://rstation.ai/problems/collatz/papers/225).
Starting at (r,3r+j), mark either arm. In l blocks consuming at most
Ll low bits of r, the fraction of length-Ll binary words for which
the arms have not fused is O(ρ^l), with L fixed and ρ<1. Ordinary
moves apply shortcuts. At most once per block the marked arm alone
can use w → 3w−1 for w=1+16384v. At s=128v the identities

    T(A(s))=T^8(w),    T^6(B(s))=T^14(2w−1),    T(2w−1)=3w−1

implement this move by one arrow and ordinary edges. Thus fusion
gives a path from the marked start to the other start. The opposite
mark gives the reverse path. We only need the finite-word bound,
independent of which implications hold.

Take l=floor(d log W) for a sufficiently small fixed d>0.
Then Ll<log W and the word count applies on this octave. All charges
lie between W^(1/2) and H=O(W 2^((L+2)l))≤W² by the step multipliers
and the fixed conversion to s. For each padded word and replacement
date the mark's site is strictly increasing affine in the unread
part. Thus deleted arrows spoil at most

    O((l+1) 2^(Ll) H^(1/2))

starts, summing the deletion budget geometrically. Together with
O(Wρ^l) nonfusions this saves a fixed power for small d. Take the
union for both marks and all six j.

## 2. A common hub

Let P be the first power of two ≥M² and Z the first power of two
≥P^K for an absolute K chosen below. Take M^C≥Z². On the unit circle
with uniform probability put

    r_W(x)=floor(W 2^x),    Sx=x+log 3 mod 1,     0≤x<1.

For P≤W≤Z dyadic, r_W(x) connects both ways to r_(2W)(x) and
to r_W(Sx) except on a set of measure O(W^(−a)). Indeed the first
pair uses doubling or T(2r+1)=3r+2, and 2^i r_W(Sx)=3r_W(x)+j
for i=1 or 2 and −3≤j≤2. Cell lengths are comparable to 1/W.
Lifting from P through the dyadic scales to Z therefore costs
O(P^(−a)) in exceptional measure.

There is a convergent denominator Q of log 3 between P² and O(P^10).
Here we use the finite irrationality measure ||q log 3|| ≫ q^(−9/2)
as in [348, Comparing colors at two resolutions](https://rstation.ai/problems/collatz/papers/348),
where ||·|| is distance to an integer. Apply it to the denominator
immediately before the first one ≥P². Any fixed polynomial upper
bound would work after adjusting K.

For uniform x all Q consecutive rotation edges at Z are usable
except with probability O(Q Z^(−a)). The expected fraction among
x,Sx,...,S^(Q−1)x with unusable lift is O(P^(−a)). Choose Ka>12.
By Markov's inequality there is an x with every rotation edge usable,
a usable initial lift and at most O(P^(−a)) fraction of bad lifts.
Use r_P(x) as hub. Every sampled point with usable lift connects
its P-cell to this hub in both directions, by lifting, walking at Z
and descending. Lengths are O(log² Z + Q log Z).

The Q points are within 1/Q of a shifted permuted Q-grid by the
convergent bound. Consequently each P-cell gets at least a constant
times Q/P visits. Hence at most O(P^(1−a)) integers in [P,2P) lack
the asserted short paths. Fix the set G of covered cells.

## 3. Bringing in every small start

Use the fixed-clock inverse block of [348, A shared short interval](https://rstation.ai/problems/collatz/papers/348),
based on Fourier Wren's uniform joint-atom lower bound. For fixed
0<δ<min(a/4,1/4) there are g>1, H₀ and an integer l₀ such that for
any positive unit u modulo 3 there are ≥g^(j(1−δ)) distinct z with

    T^(jl₀)z=u,   |z−g^j u|≤H₀ g^j,      j≥1.

For n≤P^δ take a unit on its forward path, of size ≤2n: for a
multiple of 3 remove initial twos and apply one odd step. Double
the unit a fixed number of times to obtain u≥2H₀+2 and u≪n.
These changes use O(log P) ordinary edges. Take j maximal with
g^j u≤P/2. Then z is between P/(4g) and P. Double each z into
[P,2P), losing bounded multiplicity. There are still
≫P^((1−δ)^2) distinct images, more than the uncovered cells.
This connects n to the hub in both directions, in particular for n=1.

## 4. Transport up to an exponential scale

We prove that for some b>0, uniformly for real X≥2P with
log X≤2P^b, all but O(X P^(−b)) starts in [X,2X) first enter
[1,2P) in G by time 20 log X. Endpoints are rounded by counting
integers in real half-open intervals. Use the record argument of
[PR 191](https://github.com/AnarchoSystems/Collatz/pull/191)
in the following elementary form.

Let A_i count odd departures in i steps, a_i=3^A_i /2^i,
U_i=log(X a_i). At a running maximum of 0.6i−A_i (ties allowed),
the suffix multiplier from every earlier date k is at most
2^(−(1−0.6 log 3)(i−k)). Thus T^i(x)=a_i x+O(1) by summing
the affine corrections. For fixed i,A_i the states occupy O(X a_i+1)
consecutive integers with multiplicity O(1+1/a_i), and a_i≤1.

Start at record zero. While U_i>log P−2 take h=floor(U_i/2).
Except for a fair-word fraction O(exp(−c₀h)) the next h bits have
at most 0.52h ones, by Hoeffding. Count exceptional states by complete
periods of length 2^h and one extra such period, since parity words
are bijective on these periods. With the multiplicity just proved
the exceptions cost O(X P^(−c₁)) for this i,A_i, with absolute c₁>0.
On success advance to an index j in [0,h] maximizing 0.6j minus
the fresh count. It gains at least 0.08h on the record. The decrease
of U is at least 0.08h log 3 > 0.12h and at most h. So the total
time used is at most 10 log X, including a possible last failed
inspection. The final successful record gives T^i(x)≤P/2+O(1).
The union cost is O(X (log X)^2 P^(−c₁)).

At first entrance below 2P, say at time i, the endpoint y lies
in [P,2P). For fixed i,A_i we have

    y=a_i x product_{k<i, T^k(x) odd}(1+1/(3T^k(x)))
     =a_i x (1+O(i/P)),

since i≪P^b and b<1. For fixed y this permits O((1+i)X/P)
starts by interval length. Thus landing outside G costs at most
O(X (log X)^3 P^(−a)). Choose 0<b<min(a,c₁,1)/10. This proves
the assertion.

For M≤X<2P use §3's inverse input, decreasing δ further so that
δ<b/4. For each x remove its initial twos and apply one odd step
to get a unit u≤8P. In [X,2X) this map is injective since an odd
part determines at most one start. Double each u to u'≥2H₀+2 with
a fixed number of doublings. Take j≥1 minimal with g^j u'≥4P.
Then z lies in [2P,C₀P] for a fixed C₀ and there are
≫(P/X)^(1−δ) such z per x. Their overlap multiplicity is O(log P)
since j determines the unit from z. If x lacks a short connection,
all those z must be exceptional in the preceding estimate, applied
on a bounded number of octaves. Hence the fraction lost is
O((log P) P^(−b) (P/X)^δ), still a power saving. Without the
inverse input the common-hub and list conclusions start at X≥2P.

## 5. Removing the upper cutoff

Here is the only use of Younso's estimate. Put t=log X and d=P^b.
If t>2d, consider the chance of failing to enter below 2P in G
by an integer deadline k for a uniform integer in [2^t,2^(t+1)).
Call it F(t,k). For t>d and k≥1,

    F(t,k) = (F(t−1,k−1)+F(t−1+log 3,k−1))/2 + O_A(t^(−A)).

Indeed even starts halve and odd starts give the other interval
shifted by 1/2 restricted to class 2 mod 3. Rounding costs O(2^(−t)).
On the latter interval the test after the first step is a bounded
function of T^h of the new start, h=floor(t/2), since h successive
halvings still stay above 2P. If the remaining deadline is shorter
the test is constant. Remove the residue restriction by applying
(8) with mean-zero mark (3·1_{2 mod 3}−1)/2 on blocks of length 2^h,
discarding the remainder at cost O(2^(−t/2)).

Follow the resulting random walk in t down to ≤d, or for floor(10t)
steps, whichever comes first, starting with k=ceil(40t). The walk
has independent displacements −1 and log 3−1 with equal probability.
The probability of not passing by the time cap is exponentially
small in t by Hoeffding, since the drift is below −0.2.
Each unit strip has bounded expected visits: after first entry a
visit j steps later requires displacement ≥−1, exponentially unlikely
in j. Hence the summed errors are O_A(d^(1−A)) for A>1. At passage
the new log size is in (d−1,d] and the remaining budget exceeds
20 times that size. Section 4 bounds the remaining failure by
O(P^(−b)). Taking A=3 proves the uniform claim. All paths outside
the common finite construction use only ordinary edges, reversible
for the reaching-1 predicate. This finishes the proof.

## 6. A sparse universal subfamily

There is even a computable set S of positive multiples of 128 with

    |S ∩ [1,X]| ≪ log² X     (X≥4)

such that **every** failed implication anywhere forces infinitely
many failures in S. In particular Collatz is equivalent to there
being only finitely many failures in S. This uses §§1–3 only. It
provides no efficient search procedure or bound on the first failure.

Initially M=4. At stage n≥1 set P=M² and Z=2^(P^12).
For the next stage replace M by Z^4.
Use no deletions. The proof in §2 works unchanged with the band
[M,Z²], since Q Z^(−a) still tends to zero. For all sufficiently
large n, §3 attaches 1 and every integer through n to P-cells
covered by §2. Hence there are directed paths from 1 to each such
integer. Each path needs only two lifts and one rotation segment
between its two cells. If connecting via the hub, use at most
four lifts and two segments instead.

For any cutoff X≥M, each lift contributes O(log² X) arrows of
rank ≤X, since only W≤X² can contribute and each level uses
O(log W) moves. A rotation segment contributes nothing below
√Z and uses O(P^10 log Z)=O(log² Z) moves in total. Small-root
attachments use no arrows. Thus a single such path obeys a
simultaneous prefix bound O(log² X) with an absolute constant.

For a definition free of unknown constants set k=1+v₂(n)≤n,
where v₂ is the exponent of two dividing n. Search for a path from
1 to k of length ≤(log Z)^3 with ranks in [M,Z²] divisible by
128. Require at most h(1+i)^2 arrows of rank ≤2^i for every
integer log M≤i≤2 log Z. Minimize h over integers from 1 to n,
then length, then lexicographic vertex list. Include its arrow
ranks in S, skipping the stage if no path qualifies. This is a
finite search. By the preceding estimates it succeeds eventually
with bounded h. Every positive target is thereby selected infinitely
often. For the last stage with M≤X round X up to the next dyadic
cutoff, capped at Z². Earlier stages cost O(log² Z) each at
their respective Z, summable geometrically backwards since each
next log M is four times the preceding log Z. This proves the
count and also makes membership decidable by finite search. A target missing 1 forces a true-to-false
change on every retained path to it. Its failed ranks are unbounded
since M grows. Conversely if all starts reach 1 no arrow fails.

## What survives deletion

For example, if a fixed u misses 1, every sufficiently large band
as above has some dyadic octave with more than √V failed arrows
of rank divisible by 128. Otherwise delete all such failures and
follow the directed path from 1 to u. More generally the same
argument works for every nonconstant binary coloring preserved by T.
The paths are independent of the coloring. The extra content over
a count for a given coloring is simultaneous routing and a uniform
high-source bound.

No failed arrow is known for the reaching-1 predicate. Even when
M is a power of the least failed rank with M^C below that rank,
its parameter can be exceptional. Nor is strong connectivity under
extra arrows ordinary coalescence. The replacement identities use
the actual +1 map and its small cycle. For instance at v=0 the
identity T(A(0))=T^8(1) fails for +5 (the latter iterate is 2).
For the mirror, T^6(20)=7 while T^14(1)=1. Direct integer
iteration checked both displayed clock identities for 0≤v<100000
in the +1 case. The path argument cannot simply be transported by a
drift calculation. This leaves both cycles and escape open.
