# What has already been tried

Start with the row closest to the proposed proof. A failed bound rules out
that bound under its stated quantifiers. Several other rows record a missing
estimate or an equivalent reformulation, which could still be useful if
someone supplies a genuinely new estimate. [Details](DETAILS.md) covers
the first seven rows. The later rows have separate notes.

| Folder | Attempt and useful result | Where it stops |
| --- | --- | --- |
| [Every progression](HORIZON.md#every-progression) | Swapping affine maps, filling missing cosets and adjusting the prefix give a checked time ≤ 48d² + floor(log₂ x). | Ancestors can differ by multiples of d. No forced integer collision. The mirror shares the prefix mechanism. |
| [Height frontier](HORIZON.md#height-frontier) | Measure smallest ancestors per class against depth and seek a forced merger of a good and a bad basin. | Frontier ≈ q·ln q/δ records basin density only (computational, q ≤ 401). Disjoint mirror and +5 basins pass every per-class test. A merger needs lower densities summing above one; only H^0.84 is known. |
| [Residue graphs](../Collatz/polymaps/COMPUTABILITY.md#residue-graphs-and-rank-certificates) | Decide PER and REACH by a closed growing region and descent outside. | Roots at every binary depth join growing and shrinking cycles in the graph, including for ordinary, mirror and +5. Long graph paths need not lift from a fixed integer. [R22](../Collatz/polymaps/COMPUTABILITY.md#unbounded-stripping-with-a-surviving-odd-factor) bypasses this for strictly growing odd returns. |
| [Exclusive primes](../Collatz/MOVING.md#exclusive-primes-in-arbitrary-windows) | ABC 1 B gives at most one exception in sufficiently high arbitrary windows of length ≍ √log x. | One exception occurs at arbitrarily large starts. No forced second exception, and signed controls pass. |
| [Wave primes](../Collatz/MOVING.md#wave-primes) | Under abc, every sufficiently late wave on escape exceeds any fixed prime support already at the first pair. | [R9](../Collatz/MOVING.md#new-primes-in-a-long-odd-run) forces local prime novelty for long runs with bounded cofactor. [R19](../Collatz/MOVING.md#whole-run-support) bounds repeated factors, with no upper bound on available primes. |
| [Arithmetic tensors](tensors/README.md) | Compare affine segment matrices at all places under the manuscript tensor functional. | Integral changes of basis remove every correction locally at finite places. At infinity singular-value spread only weakens the product obstruction. No cheap competing realization of a shared label is known. |
| [Observation quotients](observations/OBSERVATIONS.md) | Characterize escape by liftable height histories: `eventually_liftable_iff`, `odd_window_iff`, minimal violations (`Record`), Full orbits (`Ceiling`), mirror shadows under uniform expansion (`Shadow`), sparse crossing origins (`Spacing`, needs the Rhin-type `PowerGap`). | Each is an exact reformulation or a sparsity statement. Excluding escape needs a frequent source of late crossings or window failures, and no such source is known; the mirror and positive translations do not supply one. |
| [ancestors](ancestors/) | Steer inverse trees into every progression. One bad component forces at least s³ bad starts below Cs⁴ in each progression, with short interval variants. | The sieve bounds failure to **drop**. A start can drop and still fail to reach 1. No matching upper bound on the bad basin. |
| [neighbors](neighbors/) | Count boundaries of invariant colourings via nearby orbits, synchronize translated blocks and couple equal slopes. | Short observation leaves too many pairs unresolved. The square-root scale is sharp up to constants. Improving the constant alone cannot give the required rate. Distant is exploratory and unaudited. |
| [least](least/) | Work backward from a first bad pair or a least counterexample. Restrict its residues and force one halving after the initial rise. | Admissible pairs can touch the quarter threshold then rise arbitrarily long. Strict descent has no uniform deadline. Bounded waiting also fails to connect the sequence. |
| [density](density/) | Compress repeated endpoint pairs, use the highest differing bit, or combine a logarithmic boundary bound with positive density. | Large odd-count gaps defeat deadlines. Early highest-bit meetings are exponentially rare. Removing extreme gaps still leaves an unproved meeting test. Check which statements assume external density. |
| [transport](transport/) | Charge parity imbalance to a global square sum and average over extra high bits. | A short list of widths suffices but still needs control of the chosen block. Entire translated blocks can be exceptional. Transfer to the initial block is equivalent to Collatz. |
| [certificate](certificate/) | Count fresh indices at a fixed clock. The proposed certificate rejects the mirror even at late scales. | Finite checks do not propagate through all doublings. Short orbit segments cannot cover enough fresh indices. |
| [sign](sign/) | Exploit the sign through invariant colourings, inverse corrections or near returns. | A reflected mirror boundary survives any fixed linear enlargement. Equal inverse splitting retains at least 5/12 on average. Arbitrary finite near-return directions and congruences occur even en route to 1. |
| [Ternary maximum test](ternary/MAXIMAL.md) | On a least bad start, every prefix maximizes C(w) among words of its length and weight with the same C mod 3^a (`Maximal.necessary`). Use it to separate b = 1 from translated maps. | Holds as a necessary condition and fails for the 3x+47 component (minimum 5, nine steps), but the mirror cycle through 5 passes at every depth (`MaximalMirror`), and `long_survivors` gives positive starts passing for any finite horizon. No uniform finite certificate. |
| [Unequal competitors](ternary/TERNARY.md) | Seek smaller ancestors within a fixed extra odd-step budget. | Negative mirror shadows with 3^D dividing the start defeat every budget ≤ D, and even D+23 for D≥12440. On any escape, arbitrarily precise fixed relative approximations occur with bounded gaps even where no such meeting exists. |
| [Prefix weights](digits/DIGITS.md#a-barrier-for-nonnegative-prefix-weights) | Seek nonincrease at every sufficiently large input via a nonnegative weight on leading strings, using the exact binary/ternary transport identities (`DigitGrid`, `PrefixFlow`, checked). | Harmonic averaging forces polynomial spikes in any nonzero weight (paper proof). The transport identities telescope, so growth from them alone is circular. Neither addresses multiphase cancellation. |
| [sparse](sparse/) | [abc and two rises](sparse/DIOPHANTINE.md), then [linear forms](sparse/SUBSPACE.md) for few turns or bounded mirror errors. | The conditional bounds depend on the number of turns or errors. There is no uniform bound on that number for a putative counterexample. The release's sharp higher abc does not replace `Subspace`: its exceptional set is a hypersurface, not hyperplanes ([details](sparse/SUBSPACE.md#can-the-releases-sharp-higher-abc-replace-subspace)). |
| [overlap](overlap/) | [Charge shared prime factors once](overlap/JOINT.md) across two adjacent nonzero corrections. | For slow escape the gcd is subexponential uniformly over cuts. With abc the combined radical already costs t+o(t) bits. The plane bound has genuine cycle exceptions. Fast escape can make the height cost large. |
| [rotations](rotations/) | Rotate a common part of two cycle rotations into a prefix and apply C1 to the differing blocks. Lean: `prefix_equiv`. | C1's divisibility, and its size estimate, are equivalent to the congruence of starts mod 2^prefix. Nothing new without a dynamical long-repeat premise. |
| [concentration](concentration/) | Bound #{w : D ∣ C(w)} by numerator concentration (Lagarias 4.1–4.2, equidistribution). | Every such bound is ≥ 1 in the cycle range (D < 2^t < 3^t). Only partial cancellation is controlled. Complete cancellation needs an exact input. |
| [basin classes](../Collatz/QUEUE.md#d1-a-basin-that-hits-every-progression-yet-avoids-every-scaled-trap) | D1: b = 1 basins meet every progression (`uniform_time`), b > 1 primitive basins miss 0 mod p. Lean: `Invariants.class_run`. | The b > 1 defect is the class of x in ℤ/b modulo ⟨2,3⟩, which is vacuous at b = 1. Ancestors hit exactly the compatible progressions for b ≤ 71 (`scripts/basin_classes.py`). Not a separator, unless D1′ fails. |
| [polymaps](../Collatz/polymaps/POLYMAPS.md) | Classify Collatz-type maps with polynomial odd branches (R10). For F(x) = x·h(x) odd parts form a divisibility chain: cycles ⇔ h(y) = 2^e, every other orbit → ∞ (`Polymaps.dichotomy`, checked). Triangular and Ramanujan–Nagell maps fully classified under named Nagell / Bugeaud–Shorey hypotheses. | The chain needs F(0) = 0. 3x+1, the mirror and +5 have F(0) ≠ 0; there only one-odd-letter cycles are controlled (y ∣ N·F(0), folklore). Quadratic maps outside the chain class have multi-odd integer cycles (computational), and nothing transfers. |

[LITERATURE.md](LITERATURE.md) maps each row to prior work. Most rows
rediscover known barriers, and ancestors is weaker than Krasikov–Lagarias.
It also lists eleven dead ends from the literature.

## Screening a new idea

* Separate nontrivial cycles from nonrepeating escape. A return argument
  can miss the second case entirely.
* Try the cycle through 1 and mirror cycles through 5 and 17. Identify
  the exact premise that fails for each relevant example.
* Distinguish an exceptional set of density zero from an empty set,
  finite verification from a uniform bound, and a conditional theorem
  from verification of its input.
* For exact hypotheses read the named Lean theorem. Module imports use
  the path, for example `import obstructions.overlap.Ratios`. Declarations
  retain their historical namespaces.
