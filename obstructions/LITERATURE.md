# What was already known

Comparison of this repository with the published literature, written
2026-12-13. The Collatz conjecture remains open. "Known" means we found
the result or the same obstruction in a published source. "Folklore"
means it is a direct consequence of a standard formula that experts
would regard as routine, even where we found no explicit statement.
"Not found" means only that the sources checked below do not contain
it. It is not a novelty claim. Sources marked *secondhand* were not read
in full.

## Summary

* **Most obstruction rows rediscover known barriers.** Density, inverse
  trees, 2-adic and sign arguments, and the Diophantine bounds for cycles
  with few turns all stop where the literature stops, for the same reason.
  The ancestors row is quantitatively weaker than Applegate–Lagarias and
  Krasikov–Lagarias.
* **The Lean formalization is likely our main contribution.** We found no
  axiom-free Lean development of the Böhm–Sontacchi cycle formula, of rational
  cycles for 3x+b, of Terras-type parity steering, or of the conditional
  abc/Subspace consequences. All of these are checked here with Std only.
* **Candidates for new content, all modest.** These are the quantitative
  adversary constructions (b in a prescribed class, minimum above Lb,
  prescribed prefix, primitivity, exponentially many cycles) and the
  shared-factor estimate for two adjacent corrections. Before calling any
  of them new, read Lagarias 1990 and Belaga–Mignotte 1998 in full.

## Our obstruction rows

| Row | Closest literature | Status |
| --- | --- | --- |
| [ancestors](ancestors/) | Inverse-tree lower bounds: Applegate–Lagarias π_a(x) ≥ x^0.81 and Krasikov–Lagarias x^0.84 for **every** a ≢ 0 mod 3; Wirsching's predecessor-density program. | **Known, and stronger in print.** Our bound of s³ bad starts below Cs⁴ (exponent 3/4) is weaker than 0.84. The same bounds hold for a hypothetical bad tree, which is exactly why lower bounds on trees cannot finish the proof. Our row's "no matching upper bound" is this standard barrier. |
| [neighbors](neighbors/) | Stochastic models (Lagarias–Weiss, Kontorovich–Lagarias): log T^k behaves like a drifted random walk with √k fluctuations. Coalescence of nearby trajectories has been studied experimentally. | **Known in spirit.** The square-root scale is the random-walk fluctuation scale. The specific boundary-counting and coupling statements and their Lean proofs are ours. |
| [Surviving word collisions](ternary/Survivors.md) | [Oliveira e Silva (1999), discussion before Table 2](https://www.ams.org/mcom/1999-68-225/S0025-5718-99-01031-5/S0025-5718-99-01031-5.pdf) discards classes reached from smaller inputs. [Barina (2025), §3.3, equation (6)](https://www.vut.cz/www_base/vav_priloha.php?prilohaID=298514&vavID=197809#page=6) uses the binary affine split and tests for joining a lower trajectory. | **Known sieve principle.** Here both paths grow nominally at every prefix. The checked contribution bounds multiplicity within a fixed weight and ternary residue and exhibits a collision at 34 steps with unrestricted common continuation. No priority claim for the example or the bound. |
| [least](least/) | Residue sieves on a least counterexample: Terras and Everett stopping times, and the 2^k and 3^k sieves used in verification (Barina). Long rises: n = 2^k−1. | **Known.** Residue classes with arbitrarily long stopping times have positive density for each length. Hence no uniform deadline, which is our row's failure. |
| [density](density/) | Terras 1976, Everett 1977 (finite stopping time on a density-1 set), Allouche and Korec (below n^c for c > log 3/log 4), Tao 2019 (almost bounded values for almost all N, logarithmic density). | **Known barrier.** Density methods leave a density-zero exceptional set. Tao notes that a single constant bound for almost all N is "likely almost as hard" as Collatz. |
| [transport](transport/) | Tao 2019 uses decay of a characteristic function on 3-adic cyclic groups rather than an invariant measure, and remarks that useful invariant measures are not expected. | **Framing is ours; the barrier is known.** Our "transfer to the initial block is equivalent to Collatz" is the usual circularity of "almost all ⇒ all". |
| [certificate](certificate/) | None specific. The general lesson is that finite verification (Barina, all n < 2^71) does not propagate. | **Not found** as stated. The mirror failure is an instance of the known sign barrier (below). |
| [sign](sign/) | Lagarias 1985 and Bernstein–Lagarias 1996: on Z₂ the map is ergodic, measure preserving and conjugate to the shift. The negative integers form the 3n−1 mirror, which has cycles. | **Known barrier.** Any argument valid on Z₂, or insensitive to the sign of the translation, must fail. Our near-return and reflection results are concrete instances. |
| [sparse](sparse/) | Baker's method for cycles with few local minima: Steiner 1977 (no 1-cycles), Simons–de Weger 2005 (m ≤ 68), Hercher 2023 (m ≤ 91). Rozier 2023 relates abc to rising Collatz sequences. | **Known barrier.** Bounds depend on the number m of turns or local minima, and no method bounds m. Our conditional abc and Subspace versions are formalizations of this type of argument. Effective abc changes only constants. |
| [overlap](overlap/) | None found. | **Not found.** The subexponential gcd of adjacent corrections, and the t+o(t) radical cost under abc, are candidates for new, modest results. |
| [rotations](rotations/) | Terras 1976 and Everett 1977: the parity vector of length h determines the residue mod 2^h (a bijection). Cycle words are studied up to rotation (Böhm–Sontacchi, Steiner). | **Folklore.** The equivalence of C1 with this congruence is a short identity. The Lean statement is ours. |

## Constructions in Collatz/

| Result | Closest literature | Status |
| --- | --- | --- |
| [Finite parity matches](../Collatz/BinarySubstitution.md) | [Sharpe](https://github.com/msharpe248/collatz/blob/main/paper/rung1.tex) treats 110 and 011. [rStation 16 v3](https://rstation.ai/problems/collatz/papers/16) claims a wider automatic and primitive-substitution exclusion. | Manuscript comparisons. The direct paper argument bounds match length in terms of shift and initial bit length for binary uniform substitutions without further coding. |
| Return equation 2^t y = 3^a x + bC (`Family.realize`, `affine_trace`) | Böhm–Sontacchi 1978; Lagarias 1990 (*secondhand* via Cox–Ghosh–Sultanow, Lemma 2): every parity word s gives a rational cycle x₀ = φ(s)/(2^l−3^n). | **Known; Lean formalization ours.** |
| Cycles of 3x+b for every word (`Family.periodic`) | Lagarias 1990: integer cycles of 3x+k are rational cycles of 3x+1 with denominator k. Cox–Ghosh–Sultanow 2022 take c = 2^l−3^n. | **Known in essence.** Extra conditions ours: the cycle lies above L, b avoids a fixed modulus. |
| Cycles above L·b (`Family.normalized`) | Halbeisen–Hungerbühler 1997, optimal length bounds for rational cycles in terms of the minimum. | **Folklore** (choose 2^t/3^a just above 1). Formalization ours. |
| Two insertions, b ≡ 1 mod M with a certified unique minimum (`Pump.two_insertions`) | Lagarias 1990 conjectures every 3x+k (k ≡ ±1 mod 6) has a primitive integer cycle. Belaga–Mignotte 1998 study cycles of 3x+d. | **Not found.** Elementary and weaker than Lagarias's conjecture. Its role is as an adversary to proofs, not as number theory. |
| A5: b ≡ r mod M, minimum > Lb, prescribed prefix (`Combined.combined`); one b for all prefixes (`uniform`); ≥ 2^⌊t/8⌋/(5gt) starts per prefix (`census`); ≥ 2^N·C(Nc, a−s−N)/(5gt) per prefix, exponent → per-prefix cap ≈ 0.747 as c → ∞ (`entropy_binom`). All unconditional in the optional Mathlib check | Lagarias 1990 (annotation, read): "infinitely many k have at least k^(1−ε) distinct such cycles of period at most log k". Belaga–Mignotte 1999: at most d^(kc) periodic orbits with ≤ k odd terms (Baker–Wüstholz). The Fourier step is the Littlewood–Offord theme of Tao's 2011 post (*title and context only*). | **The count alone is known and stronger in print.** Lagarias has k^(1−ε) cycles for one k. Ours is about b^(1/8) (`census`), and b^(0.747−ε) per prefix (`entropy_binom`; the exponent is relative to log₂ of 2^t, and b ≤ 2^t). Not found: the **combination** of k in a prescribed residue class, all cycle values above L·k, and a prescribed prefix shared uniformly by many cycles of one k. Lean formalization ours. |
| Copy residue data through k steps (`Imitate.run_mod`, `imitate`) | Terras/Everett: parity vectors of length k ↔ residues mod 2^k. | **Folklore** congruence. Combining it with the pump is ours and elementary. |
| Block lemma D \| b(C_u − C_u') and the adjacent swap (`Exclusion`) | Immediate from the Böhm–Sontacchi formula. | **Folklore.** Formalization ours. |
| D = 1 only for 4−3 (`Invariants.unit_denominator`) | Special case of Catalan/Mihăilescu, elementary mod 8. | **Known.** |
| gcd(x,b) invariant along orbits (`Invariants.gcd_run`) | Standard for 3x+k with gcd(k,6)=1 (the reduction to primitive cycles in Lagarias 1990). | **Known.** |
| M ≥ 3m+5 on every nontrivial cycle (`Range`, RANGE.md) | Eliahou 1993 bounds cycle length using the min and max of the cycle; Steiner/Simons–de Weger work with local minima. *Secondhand.* | **Not found** as stated. Elementary (ordering plus `unit_denominator`). Lean statement ours. |
| M > 3.005m, √t upward band crossings, lap fractions (`Range.ratio`, `Range.Level.*`) | Rhin's linear-form bound for log 2/log 3, as used by Eliahou and Simons–de Weger for cycle lengths. | **Known tool, new combination not found.** Rhin's bound enters as the external hypothesis `Range.LogBound`. |
| Charge estimate 3m·C ≤ a·2^t·y (`Capacity.charge`), a state ≤ b·a·2^t/(3D) on every return (`Capacity.visit`), and m ≤ t^16 under `LogBound` (`Frequency.tall_min`, `Ratio`) | Crandall 1978, as quoted by Halbeisen–Hungerbühler 1997 (Lemma 8, read): m(2^l−3^n) < n(3+1/m)^(n−1) for the minimum m of a cycle with l steps and n odd steps. Eliahou 1993 (*secondhand*, via Martiny's slides): log₂(3+1/M) < t/a ≤ log₂(3+1/m). Belaga–Mignotte: t/a ≤ log₂(d+3) for 3x+d. | **Known.** At b=1 the charge bound is Crandall's lemma up to constants; combined with a linear-form bound it is the Crandall–Eliahou method. The general-b version is the Belaga–Mignotte inequality. Lean statements ours. |
| Counting starts: \|X\| ≤ t·⌊b·a·2^t/(3D)⌋ (`Capacity.capacity`) and its gap forms (`relative_gap`, `small_translation`) | Same sources as the previous row; Lagarias 1990 bounds counts of cycles per k from above only through period length. | **Not found** as a count. A one-line consequence of the Crandall-type bound (each start is recovered from a small state and the remaining time). |
| One bit per 65 steps and its excursion and frequency forms: t ≤ 232·2^q (`Branch`), population 232·2^(2q+8r) (`Excursion.population`), t ≤ 1432·H (`Frequency`), t < 100(U+1)² (`Crossings.cycle_travel`), visits ≤ k+1+kE (`Dwell`) | Parity-vector/residue bijection (Terras, Everett) and the Crandall–Eliahou inequality. No coding argument of this kind found in Lagarias's bibliographies, Eliahou, Simons–de Weger or Hercher. | **Not found.** Ingredients are folklore. The cycle statements use Rhin only through `LogBound`; the population and dwell bounds are unconditional and also hold on escapes. |
| [Four even-count labels](../Collatz/FourLabels.md) give t ≤ 22001 · 16^q at m ≤ 2^(65q) in [m,3.2m] for m ≥ 65536. | [Simons–de Weger, version 1.44](https://math.deweger.net/papers/%5B35a%5DSidW-3n%2B1-v1.44%5B2010%5D.pdf) parameterize cycles by the number of local minima. Here m denotes the minimum value. | The strip bound allows arbitrarily many turns. Few-turn estimates allow wide ranges. Neither condition follows from the other by the coding argument. |
| Order rule for two orbits within a factor 3 (`Tracking`, `short_stay`) | Coupling of nearby trajectories studied experimentally (neighbors row). | **Not found.** Elementary. |
| Common quotient of height history and residue is x mod 2^min(k,t); the history up to t=⌊log₂x⌋ isolates x (`Observation.common`, `isolate`, obstructions/observations) | Terras 1976, Everett 1977: parity vectors of length t ↔ residues mod 2^t; Bernstein–Lagarias 1996: the parity-vector map is the conjugacy Q on Z₂. | **Folklore.** Heights reveal parity (odd steps raise h by the factor 3/2, even steps lower it), so both statements reduce to the Terras bijection. Lean statements ours. |
| Escape ⇔ all late windows liftable (`eventually_liftable_iff`, `odd_window_iff`), minimal violations as approximation records (`Record`), Full orbits (`Ceiling.full_iff`) | Terras's coefficient stopping time and Lagarias's survey discuss the multiplier 3^a/2^t along prefixes; Eliahou/Crandall use the same product bounds on cycles. | **Not found** as characterizations of escape. Elementary reformulations; the records (306,485),… are convergent-type data for log₂3 (classical continued-fraction information). |
| Uniform doubling ⇔ bounded backward mirror solutions, and it forces escape (`Centered.equivalence`, `escape`) | Lagarias's survey: divergent orbits must have asymptotic odd density ≥ log 2/log 3 (folklore via the same product bound). | **Not found** as stated. Elementary; the escape direction is the folklore fact that a multiplier bounded below by 2 on blocks of fixed length precludes returns. |
| Divisor-chain maps T(x)=x·h(x) on odd x: cycles ⇔ h(y)=2^e, all other orbits → ∞ (`Polymaps.periodic_iff`, `dichotomy`); Mersenne and Ramanujan–Nagell examples (`tri_periodic`, `rn_classification`) | Conway 1972 (undecidability for multiplicative maps; their contractions divide by non-modulus primes); Kurtz–Simon 2007 (Π⁰₂-completeness, affine); Matthews–Watts (heuristics); Nagell 1948; Bugeaud–Shorey 2001 via Le–Soydan survey arXiv 2001.09617 Thm 2.1. *Survey read; primary papers not read.* | **Not found** (two searches, 2026-12-13; Carelli, ICALP 2026, arXiv 2605.15094, decides one-variable loops via affine Collatz maps only). Elementary invariant; Lean statements ours. See [polymaps](../Collatz/polymaps/POLYMAPS.md). |
| Computability of residue-polynomial maps: complexity table; two-counter machines simulated with quadratic expansions only (`Universal.simulate`, `halts_iff_fixed`, PER version `per_iff`); chain class PER Σ₁-hard for computable h (`Polymaps.halting_reduction`), decidable when S = {h(y)=2^e} is bounded (`decide_correct`, `rn_decidable`); one-prime multiplicative maps: PER, DIV, REACH decidable by multiplicative-recurrence certificates (`OnePrime.decidable_mulMap`) | Conway 1972/1987; Kaščák 1992; Burckel 1994; Kurtz–Simon 2007 (Π₂-complete); Endrullis–Grabmayer–Hendriks 2009; Lehtonen 2008; Ben-Amram 2013/15; Kurganskyy–Potapov 2015; Carelli 2026; Dhiman–Pandey 2026 (preprint). *Annotations of Lagarias's bibliographies and abstracts read; primary papers not read.* | Upper bounds and transfer of affine hardness: **folklore**. Halting reduction: **known style** (cf. Lehtonen 2008), Lean ours. Decision procedure, and universality with only quadratic expanding branches (`Polymaps.Universal.halts_iff_fixed`, cofactor stripping by x/2, x/3): **not found**. Chain maps (x+c)/2 uniformly (`lin_uniform`) and ((y+1)/2)^n (`sq_classification`, `pow_classification`, under `PowPre n`; reduced to Wieferich primes by lifting the exponent, which is **known** as a tool; Wieferich search bound 6.7·10^15 from Dorais–Klyve 2011, **known**): **not found**. One-prime decidability: one-counter argument **likely folklore** (no source found), certificate formulation and Lean ours. See [computability](../Collatz/polymaps/COMPUTABILITY.md). |
| Few cheap-radical states in a log-size window (`Moving.log_window`, `Moving.escape`) | Langevin (1990s): abc implies rad(F(a,b)) ≫ max(|a|,|b|)^(deg F−2−ε) for squarefree binary forms. Rozier 2023 relates abc to Collatz. *Secondhand.* | **Method known; application not found.** Needs the coefficient-uniform version (claimed manuscript, Theorem B) as the hypothesis `MovingBound`. Classical abc gives constants depending on F, which would not suffice. Constrains only states with rad(z)^d ≤ z^(d−1), so it inherits the sparse-row dependence on a count with no a priori bound. |
| Prime supply in orbit windows: gcd(zᵢ,zⱼ) ≤ 3^(j−i) (`Moving.window_gcd`), wave overlap ∏rad ≤ R·3^(n²) (`wave_overlap`), unique prime powers (`unique_power`, `prime_count`), dyadic count N ≤ 4(k+2)r (`dyadic_minimum`, `dyadic_escape`); under abc, exclusive primes for all but one position (`exclusive_pair`) and radical products (`pool_size`, `wave_union_large`) | No source found (web search 2026-12-14). Nearest: S-unit framing of cycle equations (arXiv 2603.11066, not peer reviewed); computed prime counts of 3n+c cycle elements (arXiv 2101.04067); Rozier 2023 (abc and rising sequences); OEIS A087228 (primes in the lcm of a trajectory). | **Not found.** The gcd bound is an immediate consequence of the affine identity (folklore type). The counts are elementary, apart from the abc inputs. On cycles, Crandall–Eliahou (`tall_min`) limits the windows to N = O(log t), so the forced counts are O(log t / log log t). See [ASSESSMENT.md](../Collatz/ASSESSMENT.md#cycle-scope-of-the-window-prime-counts). |

### External Lean formalizations

See [PRIMARY_SOURCES.md](PRIMARY_SOURCES.md), section "Verification notes".
The Merle stack (CC BY 4.0) already proves most of Lagarias 1990, except
Thm 3.3 and 4.3. It also proves Halbeisen–Hungerbühler 1997 and Steiner's
1-cycle theorem. Our `SieveProof.fiber_count` is the finite core of Lagarias
Thm 3.3 combined with high minima and a prefix. Its pigeonhole is Lagarias's.
The combination with `high_cycle` and the cycle conversion are ours.

## Known dead ends from the literature

Use these before proposing a direction. Each names what a proof would
have to avoid.

1. **Generic structure is not enough.** Conway (1972) showed that
   generalized Collatz maps can simulate any computation. Kurtz–Simon
   (2007) showed that totality for the generalized problem is
   Π₂-complete. A method that would also apply to all maps of the same
   shape cannot work, so a proof must use specific properties of 2 and 3.
2. **3x−1, 5x+1 and 3x+k.** 3x−1 (the negative integers) has three
   cycles. 5x+1 has cycles, and its stochastic model predicts that almost
   all orbits diverge, yet no divergent orbit is proved. 3x+k has cycles
   for many k. Every candidate argument must fail on at least one of
   these, and the step where it fails must be identified.
3. **Pseudorandomness is the core difficulty.** Lagarias, in the 2010
   overview, places the difficulty in the "inability to analyze the
   pseudorandom nature of successive iterates". Heuristics assuming
   independent parities are evidence, not a proof.
4. **Almost all ≠ all.** Terras, Everett, Korec and Tao all leave a
   density-zero set. No known method shrinks an exceptional set to the
   empty set. Tao: a uniform constant bound for almost all N is out of
   reach of his methods.
5. **Inverse-tree counting.** Lower bounds π_a(x) ≥ x^γ hold for every
   tree with a ≢ 0 mod 3, including a hypothetical bad one, so they cannot
   separate the components. Even γ = 1 would not exclude a second
   component.
6. **2-adic and ergodic arguments.** On Z₂ the map is conjugate to the
   shift (Bernstein–Lagarias). The integers have measure zero, and Z₂
   contains the negative cycles.
7. **Cycles via linear forms in logarithms.** Baker's method with
   verification excludes cycles with up to 91 local minima (Hercher 2023).
   Bounds grow with that number, and nothing bounds it. abc (Rozier 2023,
   and our sparse row) has the same dependence.
8. **Finite verification.** Barina (2025) checked all n < 2^71. Combined
   with the m-cycle bounds this forces any nontrivial cycle to be very
   long. It says nothing about divergence.
9. **Automated termination.** Yolcu–Aaronson–Heule (2021/2023) encode
   Collatz as string-rewriting termination. Matrix interpretations prove
   weakened systems but not the full one. Search over certificates of
   bounded size has so far failed.
10. **Analytic functional equations.** The Berg–Meinardus functional
    equations led to Opfer's 2011 claimed proof. A gap was found and the
    claim was withdrawn. Analytic reformulations are equivalent to the
    problem and carry no new information by themselves.
11. **Escape is harder than cycles.** No technique proves or disproves
    divergence for any 3x+k or 5x+1 orbit. Every cycle argument above
    (Baker, abc, block divisibility) says nothing about escape.

## Beyond the current approaches

[HORIZON.md](HORIZON.md) (2026-12-13) surveys machinery from other
fields. It adds prior art for the observations row (Rozier–Terracol,
paradoxical sequences), cycle minima (Fernández–Ibáñez, Christoffel
words) and neighbors (Petojević–Tamura). It also has two leads: H1,
explicit steering via Cauchy–Davenport, and H2, divergence via S-unit
equations.

[Verger-Gaugry](https://arxiv.org/pdf/2611.14569), preprint, Theorem 1.2(iii)
assumes bounded wave heights. [R3](../Collatz/MOVING.md#wave-primes)
uses the first pair to obtain the support obstruction in Conjecture 3.2
via abc in Lean or classical S-unit finiteness on paper. Neither gives
positive density or rules out escape.

## Sources

* openai/math Lean release, commit 0a7d702 (Apache-2.0),
  [github.com/openai/math](https://github.com/openai/math). Checked here
  on 2026-12-13 with Lean v4.34.1 and Mathlib d13f23b: effective abc
  (`ABC.Effective.explicit_abc_bound`), Vojta Theorem A
  (`Vojta.Main.truncated_height_inequality`) and sharp higher abc
  (`Vojta.Unbounded.sharp_higher_abc`) depend only on propext,
  Classical.choice and Quot.sound, and their import closures contain no
  sorry or custom axiom. The manuscripts are unrefereed; the Lean proofs
  are kernel-checked. See optional/oai-abc.

* Lagarias, *The 3x+1 problem: an overview* (2010), [arXiv:2111.02635](https://arxiv.org/abs/2111.02635).
* Lagarias, annotated bibliographies, [arXiv:math/0309224](https://arxiv.org/abs/math/0309224) and [arXiv:math/0608208](https://arxiv.org/abs/math/0608208).
* Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta Arith. 56 (1990) 33–53. *Secondhand only.*
* Cox, Ghosh, Sultanow, *Collatz cycles and 3n+c cycles*, [arXiv:2101.04067](https://arxiv.org/abs/2101.04067).
* Belaga, Mignotte, *Embedding the 3x+1 conjecture in a 3x+d context*, Exp. Math. 7 (1998), [Project Euclid](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf).
* Applegate, Lagarias, *Density bounds for the 3x+1 problem II*, [Math. Comp. 64 (1995)](https://www.ams.org/mcom/1995-64-209/S0025-5718-1995-1270613-2/).
* Krasikov, Lagarias, *Bounds for the 3x+1 problem using difference inequalities*, [arXiv:math/0205002](https://arxiv.org/abs/math/0205002).
* Tao, *Almost all orbits of the Collatz map attain almost bounded values*, [arXiv:1909.03562](https://arxiv.org/abs/1909.03562).
* Tao, *The Collatz conjecture, Littlewood–Offord theory, and powers of 2 and 3*, blog post, 25 August 2011. *Unread here.*
* Bernstein, Lagarias, *The 3x+1 conjugacy map*, [Canad. J. Math. 1996](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf).
* Hercher, *There are no Collatz m-cycles with m ≤ 91*, [J. Integer Seq. 26 (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html), with a corrigendum.
* Rozier, *Are the Collatz and abc conjectures related?*, [arXiv:2306.15284](https://arxiv.org/abs/2306.15284).
* Barina, *Improved verification limit for the convergence of the Collatz conjecture*, [J. Supercomput. 81 (2025)](https://link.springer.com/article/10.1007/s11227-025-07337-0).
* Kurtz, Simon, *The undecidability of the generalized Collatz problem*, TAMC 2007.
* Yolcu, Aaronson, Heule, *An automated approach to the Collatz conjecture*, [arXiv:2105.14697](https://arxiv.org/abs/2105.14697).
* Eliahou, *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. 118 (1993). *Secondhand.*
* Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Progr. Math. 71 (1987). *Secondhand, via Siefken, Proposition 31 (read 2026-12-13): |u₀+u₁log2+u₂log3| ≥ H^(−13.3) for H=max(|u₁|,|u₂|) ≥ 2. With u₀=0, H=t this gives the paper derivation of `Range.LogBound` in RANGE.md.*
* Halbeisen, Hungerbühler, *Optimal bounds for the length of rational Collatz cycles*, Acta Arith. 78 (1997), [PDF](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf). Read §4: Crandall's lemma and Eliahou's criterion as quoted there.
* Martiny, talk slides (Pittsburgh, 2015), [PDF](https://www.mathematics.pitt.edu/sites/default/files/Martiny%2020-min-grad.pdf): states Eliahou's two-sided min/max inequality. *Secondhand for Eliahou.*
* Langevin, *Cas d'égalité pour le théorème de Mason et applications de la conjecture (abc)*, C. R. Acad. Sci. Paris 317 (1993). *Secondhand.*
* Opfer, Hamburger Beiträge zur Angewandten Mathematik 2011-09. Withdrawn.

## To check before claiming novelty

Read Lagarias 1990 and Belaga–Mignotte 1999 in full for residue-class
control of k and for cycles with large minima. Their bibliography
annotations (Lagarias, annotated bibliography 1963–1999, items 17 and 89)
were read on 2026-12-13. They mention neither residue classes nor minima.
Lagarias's k^(1−ε) construction may give residue control easily, and
then A5 is a variant. Read Tao's 2011 post for
Littlewood–Offord equidistribution of φ(s) modulo q. Search for
"common divisor of consecutive corrections" for the overlap row.

## Fixed multiplicative periods (2026-12-14)

[Timed cycles](../Collatz/polymaps/TIMED_CYCLES.md) use the Conway-style
prime simulation described by [Endrullis et al.](https://arxiv.org/abs/0903.4366).
[Kurtz–Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf) concern
the uniform question. [Michel 1993](https://www.cs.cmu.edu/~cdm/projects/BusyBeaver/Michel1993-busy-beaver-Collatz.pdf)
analyzes particular machines. The reset, least-period count and
logarithmically rescaled runtime bound are informal folklore deductions.
No claim of a new universality theorem.

## Forced halving and denominator support (2026-12-14)

[Conway 1972](https://gwern.net/doc/cs/computable/1972-conway.pdf)
uses periodic multiplicative ratios. His
[FRACTRAN paper](https://gwern.net/doc/cs/computable/1987-conway.pdf)
and [Endrullis, Grabmayer and Hendriks](https://arxiv.org/abs/0903.4366)
give the prime-register background. [Lagarias, pp. 13 and 19](https://arxiv.org/abs/2111.02635)
discusses reaching powers of two and limits on transferring simulation
results. [Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf)
address uniform convergence over inputs. The indexed excerpt was
available for this last comparison, but direct PDF retrieval failed.

Searches for two-prime FRACTRAN programs, restricted denominator
support and multiplicative Collatz counter simulations did not locate
the exact combination of forced halving, fixed target 1 and two odd
denominator primes. [The construction](../Collatz/polymaps/TwoPrimeTarget.md)
uses a residue of the existing register powers for finite control.
Treat this as a possible folklore consequence. The prime count concerns
reduced multipliers, independently of the size of the residue table.

## Stopped ceiling transfers (2026-12-14)

[Mahler (1968)](https://ems.press/books/dms/252/4994) already
derives the ceiling recurrence for the integer parts and uniqueness
for a given initial integer part. Flatto (1992), *Z-numbers and
β-transformations*, Contemporary Mathematics 135, 181–202, develops
the symbolic approach. The latter reference and counting comparison
were checked via [Flatto, Lagarias and Pollington (1995)](https://doi.org/10.4064/aa-70-2-125-147),
which studies generalized interval restrictions on fractional parts.
The Fibonacci sieve in [CeilingTransfer](../Collatz/polymaps/CeilingTransfer.md)
counts survival of a necessary finite mask. It does not improve the
known bounds for Z-numbers. The additional construction places a
stopped recurrence in a fixed multiplicative table and computes
the rates at intermediate times. No novelty claim.

## Signed local product bounds (2026-12-14)

Read [rStation 144, v1](https://rstation.ai/problems/collatz/papers/144),
including the full proof of Theorem 14 and Lemma 13. This is a
manuscript comparison, with no claim of journal review. Theorem 14
proves local multiplicative Sidonicity for ordinary odd jumps at
minimum above 2^(8L²). Its positive dyadic truncation excludes exact
prefix cancellation. [Signed jumps](../Collatz/polymaps/SignedSidon.md)
use odd residuals instead, obtaining a relative gap for signed
terms and allowing unequal outer word lengths. The result is shared
by the mirror and +5. It supplies neither an exclusive prime nor
a uniform bound on the height of escaping orbits.
