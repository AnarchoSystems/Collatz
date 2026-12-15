# Positive parity entropy and binary digits far above the units bit

15 December 2026. **Paper proofs.** The active question is whether
the binary digits of one hypothetical escaping orbit can constrain
its parity drift. These results address the singular part and some
single-height cases of [paper 170, §6, questions 1, 4 and 5](https://rstation.ai/problems/collatz/papers/170).
The two arguments use different inputs.

1. For **every ergodic positive-entropy parity law**, averaging over
   any long interval of digit heights gives the full Lebesgue law,
   uniformly in the initial height. In particular no zero-entropy
   component survives this average. The lower bound on Lebesgue
   weight in paper 170 is upgraded to one in this case.
2. At **individual heights**, convergence to Lebesgue holds for
   positive-entropy outputs of irreducible finite-state Markov chains,
   even with periodic states or a fixed odd count per block. The proof
   extends to the summable memory condition below. It does not settle
   the individual-height question for arbitrary ergodic sources.

## A consequence for an individual integer orbit

Use T(x) = x/2 on even integers and (3x+1)/2 on odd integers, also
on the 2-adic integers. Let w_d(x) = (x mod 2^d)/2^d on the circle.
A length-n parity word is equivalent to x mod 2^n since lifting by
2^j preserves j parities and flips the next one.

Consider N consecutive distinct states in a shortcut trajectory.
This includes prefixes of one escape and least laps. Along a sequence
N → ∞ suppose the empirical parity processes (uniform starting cut,
infinite forward parity word) converge on cylinders to ν. This law
is stationary by telescoping. If ≥ δN of these states are at most
N^D for fixed δ,D > 0, then in bits

    h(ν) ≥ δ/D.

In fact for L = ceil(D log₂ N)+1, the empirical L-word entropy
is at least δ log₂(δN) by conditioning on the small states, since
there the word identifies the state. For any fixed n split L into
n-blocks and a remainder. The empirical n-word law shifted by any
offset ≤ L differs from the original in total variation by at most
L/N. Subadditivity and continuity on the fixed alphabet therefore
give δ/D ≤ H_ν(n)/n after passage to the limit. Take the infimum.

Thus if this limit is ergodic, the time statistics restricted to
odd states give uniform binary windows after long height averaging.
More precisely, for a continuous test, first take the time limit at
each fixed height, then average the resulting values over long height
intervals. Each fixed height is determined by finitely many parities.
For a positive-entropy finite-state Markov output as in part 2 the
subsequent height limit requires no averaging. Conversely, along an
ergodic limit where uniformity of long height averages fails, the
number of visits below N^D is o(N) for **every** fixed D, by passing
to a subsequence if necessary. Neither argument controls heights
moving with N in the original empirical samples.

## 1. Uniform small-set avoidance for digit blocks

Let ν now be any ergodic parity process of entropy h > 0, also
denoting its pullback by parity coding. Fix 0 < b < h. Uniformly
over offsets a ≥ 0 and sets of ≤ 2^(bn) binary strings of length n,
the probability that bits a through a+n−1 of x lie in the set tends
to zero. This also holds conditional on any fixed positive-probability
event by dividing the unconditional bound by its probability.

Indeed let P be the first a parities and Q the next n. Given P,
the digit block is a permutation of the possibilities for Q by
triangularity. First use the product of the marginals of P,Q.
By Shannon–McMillan–Breiman, Q has probability at most 2^(−cn)
per word outside an exceptional set of total probability o(1),
with b < c < h. Intersect the event of interest with this typical
set. Its product-law probability is ≤ 2^((b−c)n). The divergence
in bits from the actual joint law to the product is

    I(P;Q) = H(n) − (H(a+n)−H(a)) ≤ H(n) − nh = o(n)

uniformly in a, since conditional entropies decrease to h. The
binary event divergence bound gives actual probability at most
(I(P;Q)+1)/((c−b)n) on the intersection. The exceptional Q words
still cost o(1). This proves the assertion, including reversed
digit order.

## Removing the singular component

Let ν_o be ν conditioned on odd x. Any weak limit of averages of
(w_d)_*ν_o over intervals of consecutive heights of length tending
to infinity is invariant under both doubling and tripling. For
doubling use 2w_(d+1) = w_d modulo one and telescope. For tripling
use stationarity and

    w_d(Tx) = 3^v w_(d+1)(x) + v/2^(d+1)  (mod 1),   v = x mod 2.

For a Lipschitz test, subtract the integral at height d+1 under ν.
The even terms cancel. Summing over the interval leaves two boundary
terms and a bounded geometric error. Divide by the interval length
and by the odd probability. This is the invariance argument of
[paper 170, Theorem 1](https://rstation.ai/problems/collatz/papers/170)
with a moving lower boundary.

By the Rudolph decomposition used in its Theorem 2 the limit is
a mixture of Lebesgue and a jointly invariant measure η of zero
doubling entropy. If η has positive weight, its n-bit dyadic
partition entropy is o(n), so ≤ 2^(bn/2) cells carry mass 1−o(1)
by Markov's inequality for information. Enlarge them to open arcs
covering the cells and meeting only those cells and immediate
neighbors. Their union meets ≤ 2^(bn) cells for large n. For d ≥ n
membership requires a digit block of x in the corresponding list,
with offset d−n. By part 1 its probability is uniformly o(1)
as n grows. For each fixed n the d < n terms disappear in the
height average. The open-set inequality for weak limits now bounds
the limiting mass by the same o(1), a contradiction. Compactness
gives uniformity in the starting height.

This also gives the conclusion under ν without odd conditioning.
For the even part, partition by the first odd time j, finite almost
surely by ergodicity. On each piece x = 2^j T^j x and the conditional
law of T^j x is dominated by a constant times ν_o by stationarity.
Each height-average limit is doubling invariant and dominated by
a constant times Lebesgue, hence Lebesgue by ergodicity of doubling.
Truncate the j tail. The same domination argument permits any fixed
positive-probability conditioning of ν.

## 2. A finite-state theorem at single heights

Take a stationary ergodic process of edges on a finite strongly
connected directed graph with each edge labeled 0 or 1. Its output
is the parity process and has positive entropy. In the Markov case
all allowed edges have positive transition probabilities. More
generally suppose conditional next-edge probabilities given the
infinite past are bounded below by p > 0 for each allowed edge
and their logs differ by ≤ v_l between histories in the same state
agreeing on the last l edges, with ∑_{l≥0} v_l finite. Use versions
on admissible pasts, or essential bounds. The Markov case has
v_l = 0. No aperiodicity of the graph is required.

We show for each fixed nonzero integer frequency k that the mean
of exp(2πi k w_d) tends to zero, also conditional on the initial
odd bit. This suffices by the Fourier criterion.

### Equal-count alternatives

There is a common length L such that at **each** state we can
choose two paths of length L with the same end state and same
number of ones but different output words. Positive entropy supplies a length with
exponentially many words from some state, giving a pair by
pigeonhole. Prepend fixed paths to that state from all others,
then pad each pair identically at the end to a common length.

For a parity block w of length L and weight a write

    2^L T^L x = 3^a x + C(w).

The difference in initial x when exchanging the two paths at
state q with identical subsequent output is a fixed nonzero
rational B_q = (C(w')−C(w))/3^a, up to sign. It cannot vanish
by parity coding. At position j with A_j earlier ones this
difference propagates to the original input as

    2^j 3^(−A_j) B_q   in the 2-adics.

This is why the changes do not interact. Each keeps all later
prefix counts unchanged. Let K be a nonzero integer multiple of
each rational k B_q, with integer quotients. The phase distance
from an integer for each exchange is at least the distance for
the common multiple divided by max_q |K/(k B_q)|.

### Quiet stretches are short

Test positions j divisible by L in [d/3,2d/3]. Put R_j equal
to the centered integer residue of K 3^(−A_j) modulo 2^(d−j).
Call a test quiet if

    |R_j| / 2^(d−j) < 1/(1+2^L+3^L).

This is known from the past. Two adjacent quiet tests give the
exact equality R_j = 3^(A_(j+L)−A_j) R_(j+L). The congruence
holds modulo 2^(d−j−L) and the difference has smaller magnitude.
Hence Z = 3^(A_j) R_j is constant on a quiet run from j to i.

Almost surely A_j = ρj + o(d) uniformly in this interval, where
ρ > 0 is the output frequency of one. For large d, Z is nonzero
and differs from K since 3^(A_j) cannot divide K. With S = {2,3},
writing [·]_S for the supported part, we obtain

    3^(A_i) 2^(d−j) ≤ [Z(Z−K)]_S,
    |Z| ≤ 3^(A_j) 2^(d−j).

Apply [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf#page=4)
to X(X−K), which has distinct roots. For each ε > 0 the supported
part is O_{K,ε}(|Z|^(1+ε)). Taking logs yields A_i−A_j = o(d)
uniformly, since ε is arbitrary. Therefore i−j = o(d), and the
number of nonquiet tests tends to infinity almost surely.
This use of the S-part is related to the synchronized substitutions
of [paper 276](https://rstation.ai/problems/collatz/papers/276).
Here it controls phases of random substitutions at a fixed frequency.

### Conditional cancellation

Fix a desired number m of successful tests and a spacing R.
At the first available nonquiet test inspect the next L edges.
A success means either of the designated paths occurred. After
each attempt leave at least R intervening edges before the next
attempt. Stop after m successes or exhaustion. Each attempt has
conditional success probability ≥ p^L. For fixed m,R failure to
collect m successes has probability tending to zero. Indeed the
untruncated greedy list of attempts grows without bound, losing
only a bounded number of tests per attempt, and the probability
of taking n attempts with fewer than m successes tends to zero
by the conditional lower bound (or successive geometric tails).

Fix the past before time zero. On success partition the length-d
edge histories by leaving just the m successful alternatives
unspecified. These are full binary cubes. Changing any chosen path
preserves the graph state at its end, the success itself, all
subsequent test decisions and the initial parity. The Fourier
character on such a cube is a constant times the product of m
one-choice factors. Their phase separations modulo one are bounded
below by a positive constant depending on k and the graph.

For Markov edges the conditional weights factor exactly, with
each binary probability bounded away from zero and one. For the
memory version, split the history into pieces from each success
start up to the next, including the final piece through time d.
In each piece compute its probability with all previous successful
choices set to their first alternatives. This product weight
depends separately on each choice. Its log differs from the true
log weight, apart from the common initial prefix, by at most

    m ∑_{l≥R} v_l.

Indeed at each piece start the two pasts agree for ≥ R edges
(or coincide), and agreement grows through the piece being
evaluated. Each piece's two weights have ratio bounded in both
directions by p^(−L) exp(∑ v_l), since after the first L edges
the paths have rejoined and the remaining edges agree. Here the
variation bounds use natural logs.

After normalization the two probability laws have likelihood
ratio between exp(±2m ∑_{l≥R} v_l). The product law gives Fourier
modulus ≤ (1−κ)^m for a fixed κ > 0 by the phase separation and
the binary weight bounds. The actual modulus is at most this
plus exp(2m ∑_{l≥R} v_l)−1. First choose m large, then R large,
then let d grow. The discarded failure probability vanishes
also under odd conditioning. This proves single-height convergence.

## Limits of this method

Independent biased parities already give uniform high digits
for every positive bias below one (paper 170, Proposition 5).
The new argument also covers dependent sources with no variation
in counts across full blocks, such as independent equiprobable
01 or 10 blocks with stationary random offset. General ergodic
sources need not admit the conditional exchanges. These arguments
do not force the critical drift or exclude zero-entropy escape.
A fixed periodic orbit has zero entropy. A growing family of
cycles may have positive limiting entropy without contradiction.

The same arguments apply to fixed odd translations b in place
of +1, including the mirror and +5. The stationarity error is
multiplied by |b| and the exchange differences by b. Thus the
digit conclusion alone cannot separate the ordinary map from
these controls.

Finite checks inverted all length-14 words for b = 1,−1,5,7 and
checked each available aligned 01/10 exchange modulo 2^14.
For five successive blocks of length 2,3,4 with one zero per
block, all 32, 243 and 1024 respective words agreed with the sum of
the separately transported block contributions. These are checks
of the affine identities only.
