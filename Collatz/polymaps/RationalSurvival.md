# Two-phase escape and partial rational-base survival

**Paper theorem.** Fix a reduced rational λ=A/B>1 with B>1.
The following uniform decision problems are Turing equivalent,
preserving λ. The constructions are effective also in A and B.

* **Survival.** Given D divisible by B, E=λD, a table of D entries
  and a positive seed, does iteration continue forever? Entry r
  either stops or sends Dk+r to Ek+c_r, where c_r>r is integral
  and 0≤r<D. Thus all defined steps strictly increase.
* **Escape.** Given a positive multiplicative table modulo
  M=4p^a q^b with the two fixed interior phases of
  [#106](https://github.com/AnarchoSystems/Collatz/pull/108)
  and crossing ratio λ, and a positive start, does the orbit
  tend to infinity? Here p,q are distinct odd primes, a,b≥1,
  evens halve, 1 is fixed and each odd class multiplies by a
  positive rational integral on the entire class.

Survival reduces many-one to escape, even using just p=3 and q=5.
Conversely one escape table compiles to **one** survival table.
The oracle algorithm needs at most a computable table-dependent
number of queries, independent of the start. For an individually
fixed escape table even a many-one reduction exists, with finite
nonuniform advice described below. No decidability or hardness
of survival is assumed or proved.

[RationalSurvival.lean](RationalSurvival.lean) checks the selected
multipliers on exponent pairs, both legs, the endpoint, growth and
finite-control packing arithmetic. Residue selection, the simulation
arguments and both computability statements are informal.

## From residue stops to an orbit

Generalize the [ceiling construction](https://github.com/AnarchoSystems/Collatz/pull/109).
Use modulus 4·3^(2D)·5, start at 9^n for seed n≥1, and halve evens.
For odd x use this ordered list within its phase.

* In phase 1 modulo four, if 3^(2D) divides x, multiply by 5/3^(2D).
  Otherwise if the exponent of 3 is even, say 2r, and 3 or 5 divides
  x, use the r entry. Fix x on a stop, else multiply by
  3^(1+2c_r−2r). Fix any remaining x.
* In phase 3 modulo four, if 5 divides x multiply by 3^(2E)/5.
  Otherwise divide by 3 if possible, and fix x if not.

All tests are residue tests, denominators divide their inputs and 1
is fixed. The interior vectors are (−2D,1) and (2E,−1), preserving
their phases and giving ratio E/D. Starting with n=Dk+r the first
k steps change the exponent pair from (2n,0) to (2r,k). This pair
is nonzero even for k=0. A stop fixes the current state. Otherwise
the turn produces (1+2c_r,k), changing phase. After k return steps
and a final division by 3 the pair is (2(Ek+c_r),0). Thus one
successful step takes 2k+2 actual iterations. Infinite survival
gives unbounded stage entries, hence escape since any repeated
integer forces a bounded tail. A stop gives period one. These
conclusions concern encoded inputs only.

For binary n the new bit length is floor(n log₂ 9)+1. An explicit
table has 20·9^D slots, each needing O(1+D+E+max c_r) bits for
the multiplier (take zero for an empty maximum). The exponential
seed expansion alone precludes reading this construction as a
polynomial-time reduction in ordinary binary.

## From a table to increasing high returns

Use the odd visits and wall coordinates of #106. We supply the
details used in the reduction so the treatment of failed queries
does not depend on a conjecture about the low states. Write an odd
input as p^i q^j w with w coprime to 2pq. Each reduced denominator
divides M by taking differences on its class. Factoring off all
twos from the output gives the odd update

    (i,j,w) ↦ (i+u,j+v,rw),      r integral and coprime to 2pq.

Track (i,j,w mod M) and a flag for r>1 on each edge. This projection
determines the next edge. A repeated triple implies boundedness
exactly when no flag occurs between the copies. Otherwise the same
segment multiplies by a fixed integer greater than one on every
replay. Inserted even steps are bounded in number per odd step.

In the interior i≥a, j≥b the two odd residues modulo four determine
the entire class. By hypothesis each phase persists there with
respective displacements

    (+U,−V),  (−R,+S),      U,V,R,S>0,     US/(VR)=λ.

Every interior run exits. On wall A (i<a) use height j and on wall B
(j<b) use height i. At high visits only one wall applies. Let d≥1
bound absolute displacements. From A one step either stays on A or
enters the interior. There the second phase returns to A in at most
d additional steps. The first crosses to B. Exchange the roles on B.
Thus a short return to the same wall costs at most W=1+d steps.
Choose L=M! so powers of p,q and all cofactor factors are periodic
modulo M with period L from exponent M onwards, by finite repetition.

Choose an effective H above M+a+b+(W+M+3)d. At heights ≥H the
wall, low coordinate, height modulo L and w modulo M determine the
short return including its increment and output residue, or identify
a crossing. Indeed the high coordinate stays above both cutoffs
and M for the short test, and every crossing spends at least M
steps in the interior. There are at most N=(a+b)LM such records.

Mark an A visit that departs on a crossing. Consider a round from
a high mark to the next mark, allowing at most N short returns on
each wall. Set

    Z=VRL,     P=USL=λZ.

The start control is the low coordinate and w modulo M. For each
control and height residue modulo Z, at sufficiently large heights
the round either always fails this short-return budget or always
succeeds with a fixed output control. In the latter case raising
the input height by Z raises the output by P.

Indeed after the first wall step (α,β) the crossing takes

    k=floor((h+β−b)/V)+1

interior steps, ending at height i+α+Uk on B. Increasing h by Z
adds RL steps, keeps the low exit coordinate and cofactor residue
unchanged and raises the B height by URL. The B short returns
transport this same increase since L divides it. The reverse
crossing adds UL steps with unchanged low coordinate and cofactor
residue, giving the asserted increase SUL through the final A
short returns. The test for departure also agrees. A start that
does not depart is simply undefined.

Here is an effective cutoff construction. For each residue and
valid control try progressively larger representatives until the
bounded test stays at heights ≥H at every wall visit, including
the final departure test or detection of too many short returns.
This terminates since the two crossing heights have positive
slopes U/V and S/R with bounded errors, and the bounded groups of
short returns change height by at most NWd each. For successes
also require output height strictly greater than input, possible
since λ>1. The transport calculation preserves every test as the
representative increases by Z, including strict growth since P>Z.
Take H₀≥H above all chosen representatives.

Number the controls by s in [2,K), reserving codes 0 and 1
for constant no and yes answers. Encode a mark of height h≥H₀ as

    n=K(h−H₀)+s.

Use period D=KZ and E=KP. For each residue take its unique positive
representative in [1,D]. Encode the successful output by the same
formula or stop on failure. Each lift by D adds E to the output.
Residue zero always stops, as its code is zero.
For the yes lane send each
representative to itself plus D, extending by E on each lift.
This preserves its code. On all defined residues the offset is
strictly larger than the residue because the height increases by
at least one. Unused controls stop. This is the required single
survival table. In particular it never assumes P divisible by Z.

## Interpreting stops and counting queries

Simulate until a projected repeat, a conclusive short loop, or an A
mark of height ≥H₀. On consecutive short returns with all wall
heights ≥H, a repeated record with positive gain certifies escape
by translation. Zero gain repeats a triple. For negative gain the
short loop continues until a height falls below H, since the
record transitions are deterministic while high. Continue actual
simulation in this case.

This search terminates. Without a projected repeat i+j tends to
infinity, since there are finitely many triples with bounded sum.
There are infinitely many wall visits since each interior run
exits. Eventually all visits are arbitrarily high. If crossings
end, a repeated short record with positive gain must occur. If
crossings continue, high A marks occur.

At a qualifying mark query survival. A yes gives escape through
strictly increasing heights. On no, simulate **through** the first
failed round, keeping the repeat tests active. There are finitely
many successful rounds before failure. The failed round contains
more than N short returns on one wall, so a short record repeats
while high. The cutoff construction guarantees this high prefix.
Either the loop decides the answer or it drains to a wall visit of
height below H. Resume the search there. In particular a no answer
alone never certifies boundedness.

There are at most (a+b)HM projected low wall triples (use the union
of the two strips truncated at height H). Store their history
across queries. A second occurrence decides the answer, so at most
1+(a+b)HM queries suffice. Query seeds use O(log(2+Kh)) bits at
height h. For a fixed table these heights are O(1+log x) for
initial integer x. Indeed before the first qualifying mark the
initial interior passage costs O(1+log x) steps by unit or faster
depletion. A high short chain either crosses within N returns or
repeats and pumps, decides, or drains. Before hitting A there is
at most one B-to-A crossing after a possible initial A departure
below H₀. Every crossing has affine height with bounded error.
Visits below H₀ have only finitely many projected states and
restart this estimate at bounded height, including after failed
queries. Thus the query **seed** has O(log(2+log x)) bits. The
compiled table uses KVRL entries, with offsets obtained by the
finite representative tests. For example their magnitudes are
O(K(1+H₀+Z)(1+N W d)^2(1+d)^2) by the two floor formulas.
Neither the table construction nor simulation after a no answer
has a claimed polynomial time bound.

## Fixed tables and finite advice

For one fixed escape table, supply the true escape bits of all
low wall triples of height below H. These bits are well defined.
Two initial cofactors with the same residue induce identical
relative multipliers forever, so boundedness agrees. This is
finite advice, with no uniform algorithm asserted for obtaining
it without the oracle.

With this advice we can replace every genuine failed round at a
qualifying mark by a transition to a permanent yes or no lane.
The detail is that a draining loop may exit at different low
triples. Refine Z by a factor J divisible by every integer from
1 through NWd, and multiply P by the same factor. Rebuild the
representative tests at that period. At the first repeated record
the loop gain has magnitude at most NWd. Under a lift of the input
by JZ (using the old Z), the repeated portion is translated by
JURL on B or JP on A (old P), with identical cofactor residues.
Nonnegative gain decides locally, including the flag test at zero.
For gain −g<0 the translation is a multiple of g. The higher
copy at loop entry takes exactly that many extra units of loss
in complete loops before matching the lower entry triple. Each
extra copy stays high by translation of the observed high loop.
It therefore reaches the identical first low triple, where the
advice applies. This proves constancy on each refined residue.

For a decided failure choose any offset greater than its residue
in the desired lane modulo K. Lifts preserve the lane. Nonmarks
can still stop. Simulate the initial search on the given input,
returning a constant lane seed for a direct decision and otherwise
the encoding of the first qualifying mark. The modified recurrence
survives exactly for escape. This is a fixed-table many-one
reduction. The advice affects the compiled table, not individual
input seeds. In particular existence of an undecidable fixed
example transfers in either direction, without producing one.

## A linear advice bound for binary inputs

For a fixed escape table, the many-one preprocessing above takes
polynomial time on an l-bit input. Extract the two valuations after
stripping twos and reduce the cofactor modulo M by ordinary division.
Before the first qualifying mark there are only O(l+1) possible
wall triples by the height bound. A repeat decides immediately.
Each interior passage takes O(l+1) odd steps and all projections
use O(log(l+2)) bits. Thus even direct projected simulation to the
first mark or decision takes O((l+1)^2) projected steps. This
estimate excludes simulation after an oracle answer.

Consequently **O(l+1) advice bits suffice** for polynomial-time
escape decisions at length l. Store the survival answers for all
positive seeds up to the linear numerical bound on the first query
in the fixed-advice construction. This sharpens the general
polynomial count in [the sparse encoding barrier](FIXED_SPACE.md#4-a-compression-obstruction-and-the-remaining-boundary)
for these tables. It supplies neither a uniform algorithm to compute
the advice nor a lower bound on how much advice is necessary.

## Scope and controls

For integral λ the same transfer works. Then E is divisible by D,
so the next residue depends only on the current one. Survival is a
finite graph test. Nonintegrality permits loss of this property
precisely at the lift to the next round. For example with λ=3/2,
D=2 and c₀=1, inputs 2 and 4 map to 4 and 7 respectively. This
does not by itself imply computational universality.

For the ordinary, mirror and +5 rules the odd input 7^k loses
all k factors of 7 in one odd jump, as 3·7^k+1, 3·7^k−1 and
3·7^k+5 are units modulo 7. The same test works with arbitrarily
large primes. Fixed multiplicative tables have bounded prime
valuation changes. The projection used above already fails for
these additive rules. No conclusion on their escape follows.

Boundedness on positive integers is equivalent to eventual
periodicity. A negative escape decision gives a cycle by continued
simulation to a repeat. Only the forward construction promises a
fixed point on stopping. We obtain no bound on general transient
lengths from a query count, and no least-period or time lower
bound from the encoding.
