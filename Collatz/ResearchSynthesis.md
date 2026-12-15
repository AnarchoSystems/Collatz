# What information survives a return?

Research review • 14 December 2026 • [snapshot](https://github.com/AnarchoSystems/Collatz/tree/290a9cf8aa95f6aa8996a35d71aaca9198a55d0f)

The central distinction is whether the information discarded by a projection can change on a closed walk. It leads to three different mathematical problems. Can a finite observation be lifted to one orbit? Can an orbit realize the same observation cheaply? Does recurrence force a lift to close? These questions separate the classical problem from substantial results about restricted dynamics.

## 1. Periods of multiplicative maps — highest priority

For modulus 2^k p^a q^b, write an odd state as p^i q^j w with gcd(w,2pq)=1. A reduced denominator divides the modulus by comparing two representatives a modulus apart. Thus the outside cofactor can only acquire factors. On a closed orbit it is frozen. Successive odd visits now carry two integer displacements and a positive time cost. The number of available odd residues in the interior is at most 2^(k−1). The number of denominator primes alone misses this control information.

* [ParityStrips](polymaps/ParityStrips.md) claims eventual geometric repetition, uniformly bounded repeat length and linear transient for k=1. Its [Lean file](polymaps/ParityStrips.lean) proves local arithmetic including multiplier_eq and odd_step_two_pow_dvd_iff. The passage through strips and the global time bound remain obligations.
* [LinearPeriod](polymaps/LinearPeriod.md) for k=2 claims linear **least period for periodic inputs** and an ultimately periodic spectrum. [ModFour](polymaps/ModFour.md) gives a sharp test. Each transfer 9→5 costs one step, a turn costs one, and the reverse sweep and final turn give 2n+2 from 9^n. Establish minimality by excluding all earlier returns, not just evaluating the endpoint. Check the actual residue table against the abstract stages in [ModFour.lean](polymaps/ModFour.lean).
* [TwoPhase](polymaps/TwoPhase.md) treats eventual boundedness. The expanding nonintegral return is excluded. It must not be discarded in a classification of all starts. [RationalSurvival](polymaps/RationalSurvival.md) and [SurvivalPaths](polymaps/SurvivalPaths.md) distinguish a path of compatible residues from a positive integer realizing it. Test 3/2 with stops before generalizing.
* [PeriodThreshold](polymaps/PeriodThreshold.md) and [TwoPrimeTarget](polymaps/TwoPrimeTarget.md) use additional binary control. State the quantifiers for one fixed map, input length and cofactor. Formalize the machine semantics and simulation in both directions. The arithmetic code lemmas alone cannot imply undecidability.

### A reusable intermediate theorem

Let z be a periodic sequence of integer heights of period m>0. Suppose the height increments have period p>0. Then p is a period of z. Indeed z(i+p)−z(i) is independent of i by subtraction of consecutive equalities. Call the difference d. A maximum on the first m terms is a global maximum by reduction modulo m, hence d≤0. A minimum gives d≥0. Equivalently, m repetitions translate by md while advancing mp steps, so md=0. The proof works coordinatewise and the repetition proof extends to torsion-free abelian groups.

Consequently, for a purely periodic boundary trajectory with deterministic records in a set of size N, record-dependent displacements, no crossings, a frozen cofactor and a faithful reconstruction from record and height, the projected least period equals the least period in boundary visits. The actual elapsed time for one such lap is at most NUS when a visit spans at most U odd steps costing at most S each. Prove the bound first. Equality of *original-step* least periods needs the boundary section to see all earlier returns. The test z(i)=i shows why periodicity of the lift is necessary. A two-state toggle over one constant record shows why hidden torsion matters. For the affine shortcut even the displacement premise fails at high odd multiples of 7 under all three corrections +1, −1 and +5.

This is a way to isolate the hard part of the proof. Construct a valid finite record **across first returns**, including residue thresholds and costs, then analyze opposite crossings. A finite transition graph by itself cannot certify this. The ultimate spectrum also needs a converse lifting every proposed progression and a treatment of finite exceptions. Do not infer a uniform algorithm from a table-dependent bound.

## 2. Finite witnesses and the cost of changing them

[Uniform](../optional/sieve/Sieve/Uniform.lean), Collatz.Steer.uniform_time_all, supplies j,t for each progression x+d j and target not divisible by three. Shrinking congruence neighborhoods still permits different j. This phenomenon has a useful quantitative dual in [Scale](Scale.lean) and [Tradeoff](../optional/sieve/Sieve/Tradeoff.lean). The finite family construction varies the translation b. In the relative-gap regime the capacity bound charges each start to a small point and a time. Summing the disjoint prefix classes forces

    3 binom(t,a) ≤ 2^loss (5gt) ((9L+4) b a t).

Collatz.SieveProof.tradeoff is a finite inequality. The entropy-rate conversion in [Assessment](ASSESSMENT.md) is a separate task, including positivity, scale limits and the order of quantifiers in g,R,t. This can rule out a proposed construction at fixed translation without excluding a single exceptional orbit. Compare the [finite-witness comparison](../obstructions/CONSOLIDATION.md) and [steering cost](../obstructions/SteeringCost.md).

[BinarySubstitution](BinarySubstitution.md) also charges long observations to a resource, here initial bit length and shift. Separate C(1+s+log x) for a binary fixed word from the shift-uniform coded claim in unmerged [#92](https://github.com/AnarchoSystems/Collatz/pull/92). A qualitative nonautomaticity theorem supplies neither rate. Test the additive shift explicitly. Repeated finite windows cannot by themselves identify a single infinite witness.

## 3. Arithmetic costs of simulation

[SupportCost](polymaps/SupportCost.md) suggests a more portable principle than a rank bound. On a tagged path with payload u_i, identify samples with equal normalized payload 2^E_i u_i/A_i. Between classes the nonzero integer defect is divisible by gcd(u_i,u_j) and smaller in absolute value than 2^(T_j−T_i). A shared large divisor therefore forces time separation. Within a class strict binary valuation loss explains the exception. Keep one largest representative per class or require equal valuations. In particular one cannot turn a sum of class maxima into a sum over visits without an extra hypothesis.

The analytic target is the dependence on support size **chosen after the path**. Separate the defect estimate, representative selection, relative-scale packing and clock amortization. Inspect color_sum_bound and divisor_charge in [the source](polymaps/SupportCost.lean). [Translated visits](polymaps/TRANSLATED_VISITS.md) instead fixes a group and uses unit equations. Uniformity in the group and uniformity in the path are distinct. Both directions deserve study even if classical convergence is settled independently.

## Prior art and adoption

* [Automatic, primitive, and nonprimitive parity, Theorem 1](https://rstation.ai/problems/collatz/papers/16) already states the positive rational automatic case. For positive odd b, x↦x/b intertwines the b-shortcut with the ordinary rational shortcut and preserves parity. This covers the qualitative positive-b automatic consequence, including shifts by closure under deleting a finite prefix. It does not by itself cover negative b. Compare [the subsequent discussion](https://rstation.ai/r/collatz/posts/28) for quantitative estimates before claiming priority. Classify the overlapping corollary as known. Priority for effective finite bounds remains unresolved.
* [Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) study the generalized all-input question. Compare the specific fixed-table, single-input reductions with [Conway](https://gwern.net/doc/cs/computable/1987-conway.pdf) and [Michel](https://www.cs.cmu.edu/~cdm/projects/BusyBeaver/Michel1993-busy-beaver-Collatz.pdf). A universal simulator is established background. Track whether compilation preserves forced halving, prime support, first return, and bit length. [Two-dimensional VASS with one test](https://doi.org/10.4230/LIPIcs.CONCUR.2020.37) is a different comparator. Here boundary dispatch may read both counters and residues, and the question concerns weighted periods. No direct reduction has been established.
* [Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604) bound nondegenerate solutions in a finite-rank multiplicative group. The nondegeneracy and conversion from distinct solutions to sample occurrences must be explicit. A size-weighted estimate with variable supports requires a separate comparison with gap principles for S-units.
* No independent adoption was substantiated by repository-name and URL searches. Similar questions and earlier proofs are not evidence of reuse. No manuscript qualifies yet. In particular no priority is claimed for the periodic-height observation.

## Review standard

The [register](ResearchRegister.md) identifies source sections, prior proposals and Lean files for review. Unresolved covers unverified implications as well as open conjectures. A proof failure only identifies an obligation. Preserve the full statement and record any conditional fragment separately. Require a reviewed implication from the exact published hypotheses to the exact conclusion, including effectivity, before treating a paper proof as formal. The [research queue](FormalizationQueue.md) records the first dependency cuts.
