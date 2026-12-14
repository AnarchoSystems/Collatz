# Residue paths for rational survival

**Paper results.** For the partial tables of
[#110](https://github.com/AnarchoSystems/Collatz/issues/110),
survival has a computable rational natural density with a power
saving in the counting error. This need not decide individual
seeds. A second graph test gives an explicit logarithmic decision
bound if every cyclic component outside the permanently safe
region is a simple cycle. In the absence of a safe region this
test proves termination for every positive seed.

Write D=dB, E=dA, with A>B>1 coprime and d positive. Each residue
r modulo D either stops or sends Dk+r to Ek+c_r with c_r>r.
All defined steps increase. A seed survives t steps if these t
steps are defined, even if it then stops. Survival without a time
limit means never stopping.

## One path, one class

Use all D residues as vertices. Stops have no outgoing edge.
From a defined r draw edges to all B residues equal to c_r
modulo d. For **every** graph path of t edges, including its
terminal vertex, exactly one class modulo D·B^t follows that path.
Use positive representatives, or include 0 temporarily for counting.

At t=0 this is the starting residue. Adding D·B^t j to a seed
preserves the path and adds D·A^t j to the endpoint, by cancellation
of B at each of the t steps. For a defined terminal vertex the
next image therefore changes by d·A^(t+1) j. As j ranges from
0 to B−1 this hits each allowed successor once, since A is a
unit modulo B. These are all the lifts. An undefined vertex
admits none. Induction proves both existence and uniqueness.

Thus for adjacency matrix G (row to column), the number of seed
classes with start in I and endpoint in J after t steps is

    1_Iᵀ G^t 1_J      modulo D·B^t.

In particular this counts paths entering any specified closed safe
component by time t, by taking J to be that component and I all
vertices. Taking I=J there gives |J| B^t. More generally the
first entrance counts are obtained by restricting earlier vertices
to the complement of J.

This gives exact finite multiplicities beyond the
[residue graph obstruction](../../obstructions/README.md#what-has-already-been-tried).
A path of every length still need not come from one positive seed.
The common-word congruence and periodic-branch argument have a
precedent in [Akiyama, Marsault and Sakarovitch, Lemmas 10–11](https://dmtcs.episciences.org/en/articles/4331/download).
Their labels are rational-base digits. Here paths specify residues,
the offsets are arbitrary subject to strict growth, and stops are
allowed. We prove the estimates directly.

## Density and an effective error

Let S consist of vertices from which no stop is reachable. These
are permanently safe, including any feeders with this property.
Write U for the remaining vertices other than stops. Outside S a
stop is reachable in at most D edges. With each outgoing edge
given weight 1/B, the probability of still being in U after D
steps from U is at most θ=1−B^(−D). This describes counting over
complete periods, without an independence assumption on any
particular integer. Iteration gives at most

    D B^t θ^floor(t/D)

paths staying in U through time t. In particular with
ρ=B θ^(1/D) and any computable ρ' strictly between max(1,ρ) and B,
this is O((ρ')^t). All constants here may depend on the table.

Set h=1 on S, h=0 at stops, and h(r) equal to the mean over the
B successors on U. The block bound proves uniqueness by contraction
on U after D iterations and convergence to the probability of
hitting S. This finite linear system gives rational h. For X≥1,

    #{surviving n in [1,X]} = X (Σ_r h(r))/D + O(X^δ),
    δ = log_B ρ' < 1.

Indeed take t=floor(log_B X). Each unresolved path accounts for
at most 1+X/(D B^t) integers, bounded independently of X. The
first-entry paths into S at depth i≥1 number at most B times
the unresolved count at i−1. Counting each such disjoint cylinder
up to depth t costs at most one unit of rounding error per path,
O((ρ')^t) in total including depth zero. The missing probability
times X is also O((ρ')^t) by the same unresolved bound. Thus even
survivors never reaching S number at most O(X^δ). Density is
positive exactly when S is nonempty. Zero density alone does not
imply universal termination.

Replacing S by a chosen closed strongly connected component as the
target, and assigning zero at other closed components and stops,
gives the same estimate for entry to that component. Every vertex
can reach some closed component or stop in at most D edges, giving
the same block bound outside this union.

## What a repeated cycle word forces

Consider m successive internal edges in a simple directed cycle
component of length p, starting at integer x. For m≥p the values
x and y reached p steps apart share m−p edges and their final
residue. Thus D·B^(m−p) divides y−x. The p-step affine composition
along this word has slope (A/B)^p and a unique rational fixed
point. If y=x, the seed is that point, and the observed integral
cycle repeats forever. The strict growth hypothesis excludes this
alternative here. Otherwise let M=E+1+max c_r (use zero for an
empty maximum). Each step from a positive input z is at most Mz.
Consequently

    D B^(m−p) ≤ y−x ≤ M^p x,
    m ≤ p(1+log_B M) + log_B x.

The second bound holds also for m<p. In particular repetition of
the word forever is impossible, even though its finite prefixes
all lift. This conclusion needs the gap divisibility, not just
a count of possible seeds.

Suppose each strongly connected component within U is a singleton
without a loop or has exactly the internal edges of one directed
cycle. Stop the decision procedure upon reaching S or a stop.
Charge the departing edge to each component. Put

    c = 2+D(1+log_B M),   R=1+c log_B M,   C=D c R^(D−1).

Starting a component at x costs at most c(1+log_B x) steps
including departure. The quantity 1+log_B x increases by at most
a factor R per component. Components cannot be revisited after
departure, so at most C(1+log_B n) steps suffice. In a fixed
table this is polynomial time in binary length, since intermediate
bit lengths are O(1+log n). If S is empty all seeds stop within
this bound. With branching components the argument gives no such
decision rule.

## A consequence for two-phase escape

Use the fixed-table reduction of
[#111](https://github.com/AnarchoSystems/Collatz/pull/111), with
its finite advice for low returns. Its first seed is numerically
O(l+1) for an l-bit input and its preprocessing takes polynomial
time. For this one compiled table the linear advice bound there
improves to **O((l+1)^δ) bits** for some δ<1. Take X a linear upper
bound on the seeds and run all seeds through floor(log_B X) steps.
Only O(X^δ) remain in U. Store one survival bit for each of those,
in numerical order. Reconstructing the list and looking up the
input uses polynomial time in l. This counts advice, without
providing a uniform procedure to obtain it. Under the simple-cycle
test on the compiled table, the fixed problem is in P, with the
finite low-return data hardwired.

## Times and controls

For the forward transfer of #111, if n₀=n and a stop occurs at
n_t, the time from 9^n to the first fixed point is exactly

    Σ_(i<t) (2 floor(n_i/D)+2) + floor(n_t/D).

Indeed the stop occurs at the outward turn, with no return leg.
All earlier multipliers differ from one. The logarithmic bound
above gives polynomial time in n for these transients via n_i≤M^i n.
It does not give a logarithmic bound on actual orbit time.

* With D=2, E=3, c₀=1 and odd inputs stopped, the live graph is
  a single loop with an exit. Start at n=2^m−2 for m≥2. The
  quantity n_i+2 is 3^i 2^(m−i) through i=m. Exactly m steps
  succeed. Orbit time is Θ(3^m), since the stage costs sum a
  geometric progression and the final outward leg alone has this
  order. All encoded starts converge to fixed points.
* The two masks of [#109](https://github.com/AnarchoSystems/Collatz/pull/109)
  use D=8 and E=12. The unshifted ceiling has c₀=0. Translate
  by writing the old seed as n+8, so the new offsets are
  ceil(3r/2)+4 and masks are unchanged. This covers old seeds
  above eight, with smaller seeds handled by stopping or reaching
  this range by strict growth. Both graphs have S empty. From 0
  there are internal choices 0 and 4, with a path back via 6,5 and
  an exit via 2 to 3. Thus branching remains, and neither mask
  is settled by the simple-cycle criterion.
* For B=1 each vertex has only one possible successor. The modulus
  stays D and the path count still holds. A repeated live vertex
  proves survival directly. With D=2, E=4, c₀=2 and odd inputs
  stopped, all even seeds survive with constant residue. The
  increasing divisor B^(m−p) used above is lost.
* For the ordinary, mirror and +5 shortcut rules the even slope
  is 1/2 and the odd slope 3/2. A common endpoint lift by A^t
  independent of the path fails already at one step. On input 3
  the odd outputs are 5, 4 and 7 respectively, so even the residue
  successor can distinguish the mirror. None satisfies the
  strict-growth hypothesis. These tests decide neither cycles
  nor escape for these additive maps.

## Finite checks

Computational evidence from direct iteration over 1 through D·2^t
for A/B=3/2. Count a seed when the first t steps succeed, without
testing the endpoint for a further step. Columns use the loop
example above, the two unshifted ceiling masks in order
{3,7}, {1,3,7}, and the mixed example below.

| t | loop | first mask | second mask | mixed |
|---:|---:|---:|---:|---:|
| 1 | 2 | 12 | 10 | 10 |
| 2 | 2 | 20 | 14 | 18 |
| 4 | 2 | 52 | 32 | 66 |
| 8 | 2 | 356 | 146 | 1026 |
| 12 | 2 | 2440 | 674 | 16386 |

The mixed table has D=8 and entries (4,2,4,stop,8,stop,9,stop).
Vertices 0 and 4 form a closed safe pair, and 2 goes straight
there. On 1 and 6 the equations are h₁=(1+h₆)/2, h₆=h₁/2.
Hence h₁=2/3, h₆=1/3 and the exact survivor density is 1/2.

## Formal scope

[SurvivalCount.lean](SurvivalCount.lean) checks lifting a partial
run, the terminal-weight counting identity over a complete period
and distinctness of sibling targets. [SurvivalPaths.lean](SurvivalPaths.lean)
checks the common-word gap argument. The graph interpretation,
density estimates, component bounds and complexity deductions
are paper proofs.
