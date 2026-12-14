# The stopping-time law for a single transfer cycle

**Paper theorem.** For the tables below every positive seed stops.
Nevertheless normalized time can have an infinite limiting mean.
A single simple cycle gives a stepwise power tail with explicit
oscillations and no logarithmic factor. Empirical moments converge
below the critical index, grow logarithmically at it and grow as a
power above it. Without a cycle the limiting law has finite support.

## Seeds and clock

Fix D=dB and E=dA for d≥1 and coprime A>B>1. Write λ=A/B.
Sample an integer exponent m uniformly from 1 through X. The
corresponding initial map value is 9^m. This is a sample over
exponents, with no assertion about uniform ordinary starting values.

Put n₀=m. At n_i=Dk_i+r_i, with 0≤r_i<D, either stop according to
the residue or take one successful step to n_(i+1)=Ek_i+c_(r_i),
where c_r>r. All defined steps increase. Let τ be the number of
successes before stopping and use the clock

    T = Σ_(i<τ) (2k_i+2) + k_τ,       Y = T/m.

This is the time to the first fixed point in the transfer of
[#111](https://github.com/AnarchoSystems/Collatz/pull/111).
The first leg and return each take k_i iterations, with two phase
changes. A stopped turn has only the first leg. We use the formula
as a definition, independently of any unmerged module.

From a defined residue r draw edges to all B residues equal to c_r
modulo d. Stops have no outgoing edges. Assume exactly one cyclic
strongly connected component, with its internal edges forming a
simple directed cycle of length p, including the possibility p=1.
There are exits since B>1. We also treat an acyclic graph separately.

## Exact counts and a finite cutoff

Let H_t count all paths of length t edges and N_t those ending at a
stop. Count the initial and final vertices as part of the path.
In particular H₀=D and N_t=H_t−H_(t+1)/B.

The path hypothesis of [#113](https://github.com/AnarchoSystems/Collatz/pull/113)
holds here directly. Each path specifies exactly one class modulo
D B^t. At t=0 this is the starting residue. Adding D B^t j preserves
the path and adds D A^t j at its endpoint, by the step formula.
On taking another defined step the new endpoint changes by
d A^(t+1) j. As j runs from 0 to B−1 this exhausts the successors
without repetition. This proves the assertion inductively.

For t>2D any path meets the cycle. Its portion before first entry
and after last exit has total length at most 2D. Between these
portions it follows the unique internal route. Inserting a full
lap at first entry bijects paths of length t with those of length
t+p, preserving their endpoints. Indeed the longer path has at
least p internal edges to delete. Thus H_t and N_t are bounded
and eventually periodic. Write H*_j and N*_j for their eventual
values at t congruent to j modulo p. Each H*_j is positive by
following the cycle. Some N*_j is positive since an exit leads
through an acyclic region to a stop.

There is also a **uniform cutoff for individual seeds**. If the
internal segment has q≥p edges, let x be the parameter on entry
and y its value one lap later. The two values share q−p edges
including the final residue, so

    D B^(q−p) divides y−x,       0 < y−x ≤ M^p x,

where M=E+1+max c_r bounds the one-step growth factor. Also
x≤M^D m. Thus τ≤log_B m+O(1), with a table-dependent constant.
This applies to arbitrarily long prefixes and excludes an infinite
run. The strict inequality uses growth, which path counts alone
do not establish. In an acyclic graph τ<D.

## The actual normalized clock

Put Δ=E−D. Each successful edge satisfies

    Δ(2k_i+2) = 2(n_(i+1)−n_i) + 2(Δ+r_i−c_(r_i)).

Adding the stop cost gives the exact identity

    D Δ T = (E+D)n_τ − 2D m
             + 2D Σ_(i<τ)(Δ+r_i−c_(r_i)) − Δ r_τ.

Since n_(i+1)=λ n_i+O(1), summing geometric errors gives
n_t=λ^t m+O(λ^t), uniformly up to the stop. Hence for τ=t,

    Y = w_t + O(λ^t/m),
    w_t = C λ^t − b,    C=(λ+1)/(D(λ−1)),   b=2/(D(λ−1)).

In particular w₀=1/D and w_t≥λ^t/D. Omitting the final quotient
would change C. On each particular stopped path Y=w_t+e/m
exactly for a rational e fixed by that path, since every step is
affine there.

## Limit law and tail

For fixed t the limiting proportion with τ=t equals N_t/(D B^t).
The limiting proportion with τ≥t is H_t/(D B^t), tending to zero.
Truncate to finitely many t, use the clock estimate and then let
the truncation grow. This proves weak convergence of Y to W with

    Pr(W=w_t) = N_t/(D B^t).

There is no mass at infinity. Equivalently the duration τ in the
limit has the absorption law obtained by starting at a uniform
vertex and choosing a uniform successor at each step. This is
the usual [discrete phase-type framework, §2](https://www2.imm.dtu.dk/pubdb/edoc/imm6944.pdf#page=18).
Here the integer path count justifies the weights. There is no
randomness assumption about the successive steps of a fixed seed.

For w_(t−1)≤u<w_t, t≥1,

    Pr(W>u) = H_t/(D B^t).

At a threshold exactly w_j the empirical strict tail can differ
from this limit-law tail. Add the proportion of length-j stopped
paths with e>0, each weighted by 1/(D B^j), to obtain the limit of
the empirical strict tail there. At continuity points the tails
agree in the limit.

In the cyclic case put α=log B / log λ. As u tends to infinity,

    liminf u^α Pr(W>u) = C^α min_j H*_j / (D B),
    limsup u^α Pr(W>u) = C^α max_j H*_j / D.

Indeed the rescaled tail increases within each displayed interval,
whose lower and upper endpoints are asymptotic to C λ^(t−1) and
C λ^t. Thus the tail has order u^(−α) with no extra logarithm.
The moment of order s>0 is finite exactly for s<α. The acyclic
case has bounded support and all positive moments finite.

## What finite samples actually average

Let F_s(X) be the average of Y^s over the X exponents. In the
single-cycle case,

| Range | Result |
|---|---|
| 0<s<α | F_s(X) tends to E[W^s] |
| s=α | F_s(X) = (C^α/D) mean_j(N*_j) log_B X + O(1) |
| s>α | F_s(X) = Θ(X^(s/α−1)) |

To prove this, each t contributes N_t X/(D B^t)+O(1) seeds by
bounded path multiplicity. There are none above log_B X+O(1).
Since Y=O(λ^t), the contribution from t≥L is bounded by a constant
times the sum over that range up to the cutoff of

    (λ^s/B)^t + λ^(st)/X.

Below α the first sum decays geometrically in L and the second
vanishes as X grows. This gives convergence by fixed-depth
truncation. Above α these sums give the stated upper bound.
For the lower bound choose t=floor(log_B(X/(2D))). A class
following the cycle for t edges has a representative in (X/2,X]
since D B^t≤X/2. For this large seed the uniform clock estimate
gives Y bounded below by a positive constant times λ^t, even
if the actual stop occurs later. One such term suffices.

At equality replace Y^α by w_t^α. The error per seed is O(B^t/m)
by the relative clock estimate and the mean value theorem for
large m, enlarging the constant for the remaining finitely many
seeds. The sum of 1/m in one class up to X is at most
1+(1+log X)/(D B^t) by comparison with the harmonic series.
After summing through the cutoff and dividing by X the replacement
cost is O(1). Rounding the class counts costs O(Σ B^t/X)=O(1)
over the same range. Finally w_t^α/B^t=C^α+O(λ^(−t)).
Summing the periodic N_t proves the coefficient. In the acyclic
case the bounded duration gives convergence for every s directly.

For the mean the critical equality A=B² is impossible in reduced
form with B>1. When A>B² the average diverges as a power although
every encoded start reaches a fixed point. The cutoff concerns
recurrence steps. The initial bit length is floor(m log₂ 9)+1,
and a value at a successful stage boundary has bit length
floor(n_i log₂ 9)+1. Neither value magnitude nor bit length counts
the ordinary map iterations measured by T.

## Examples and checks

For D=B=2 let even inputs 2k go to Ak+1 and let odd inputs stop.
The live vertex 0 has successors 0 and 1. Here H_t=2 and N_t=1
for all t. With A=3 the limiting mean is 3 by summing
(5(3/2)^t/2−2)/2^(t+1). With A=5 the limiting mean is infinite
and empirical means grow as Θ(X^(log₂(5/2)−1)). Both tables have
the same residue graph and the same period-one outcome.

For an acyclic control take D=4, E=6 with only 4k going to 6k+1.
Its successors are 1 and 3, both stops. The limiting weights
are 3/4 at 1/4 and 1/4 at 7/8, with mean 13/32.

The following finite values count seeds surviving at least t
successes over 1 through D B^t. Clocks include the final quotient.

| Table | Counts at t=0,…,5 | T for m=1,…,8 |
|---|---|---|
| A=3, D=2 | 2,2,2,2,2,2 | 0,13,1,9,2,50,3,16 |
| A=5, D=2 | 2,2,2,2,2,2 | 0,50,1,11,2,46,3,20 |
| Acyclic | 4,2,0,0,0,0 | 0,0,0,5,1,1,1,9 |

[TransferClock.lean](TransferClock.lean) checks the telescoping
identity on finite traces. [TransferTail.lean](TransferTail.lean)
checks finite example arithmetic. The general path count, cutoff,
asymptotics and probability statements here are paper proofs.

## Barriers and comparisons

For integral λ the next residue depends only on the present one,
since D divides E. A defined cycle then has no exit. With D=2,
E=4 and c₀=2, all even seeds stay even forever if odd seeds stop.
The increasing divisor in the cutoff proof has disappeared.

The [residue-graph and R22 discussions](../../obstructions/README.md)
warn that long graph paths may fail to lift from a single seed.
Here all finite paths lift but no seed stays on the cycle forever.
The exponent uses the common slope and single-cycle graph shape.
It gives no general test for escape or for nontrivial periods.
The ordinary, mirror and +5 shortcut maps have slopes 1/2 and
3/2 depending on parity and lack strict growth. At input 3 their
outputs are respectively 5, 4 and 7. The mirror already decreases
on its next step from 4. We cannot assign these maps a common
tail exponent by this argument.
