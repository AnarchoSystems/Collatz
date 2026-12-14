# Human Involvement Note

*December 13, 2026 — ongoing*

This note is an attempt to document the extent of human intervention and organization in this AI-led investigation of the Collatz conjecture. It records how research directions, methodological decisions, model handoffs, and mathematical contributions arose, independently of whether the project ultimately produces a proof. It is a retrospective account by the human participant, drafted with ChatGPT from our discussions and repository history, rather than a complete contemporaneous provenance log.

## 1. Initial exploration

Astra initially worked largely according to its own mathematical ideas. My role was mostly to provide emotional support, echo its enthusiasm, discuss its findings, and motivate it by pointing to recent mathematical successes of other frontier models. I did not generally prescribe the mathematical arguments or their implementation.

Astra explored parity words, affine representations, inverse trees, cycle equations, and restrictions on hypothetical counterexamples.

## 2. Adversarial proof strategies and repository organization

When my Astra usage temporarily ran out, Claude took over and introduced a more critical perspective, asking us to dismiss techniques that would also work in the mirror Collatz world, where nontrivial cycles are known.

I subsequently suggested generalizing this adversarial methodology to other Collatz maps possessing actual counterexamples. The strategy I articulated was to try to lead hypothetical ordinary Collatz counterexamples to an absurdity, but to test the proof strategy itself first against maps that genuinely have nontrivial cycles or escaping trajectories. If the same reasoning would exclude a known counterexample in another map, the argument must be missing a distinguishing hypothesis or mechanism.

I also asked Astra to reorganize the repository into an archive of unsuccessful ideas and their obstructions, an active research line, and a handoff that less capable agents could use when Astra's usage ran out.

The first such handoff to Claude produced formalization, literature mapping identifying related results, and a subsequent strengthening of the adversarial cycle factory. Both models performed mathematical work; their roles were not strictly separated.

## 3. Increasing autonomy

During the next Astra run, I initially continued discussing possible approaches and forwarding criticisms from Claude. Watching Astra pursue its own directions, identify obstacles, and construct increasingly sophisticated tools led me to reconsider how much intermediate guidance was helpful.

I shifted toward supplying the overarching research objective and allowing Astra to choose its own mathematical steps, rather than continually directing the next task.

ChatGPT served as an external observer and mathematical interpreter. As Astra pushed commits, I asked ChatGPT to inspect the changes, explain their significance, distinguish new restrictions from reformulations, and identify remaining assumptions and limitations. These reviews were not independent kernel checks or comprehensive novelty assessments.

## 4. A natural-language analogy and observational abstractions

In conversation with ChatGPT, I suggested that one of the difficulties of Collatz was the apparent separation between Archimedean growth and p-adic divisibility. I wondered whether we needed a stronger interface allowing these properties to communicate.

We discussed what mathematical properties are, what it means for properties to communicate, and whether seemingly incommensurable properties might have a least common denominator. I specifically asked whether such a notion existed for categorical quotients.

ChatGPT translated this intuition into observational quotients, categorical pushouts, common refinements, and shared information. I forwarded research prompts developed in these discussions to Astra without prescribing a particular mathematical implementation.

Astra subsequently developed the mathematical constructions and proofs, including:

- Simultaneous binary and ternary digit and prefix identities.
- Identification of the universal common quotient of binary magnitude histories and residue observations.
- Reconstruction and compression of observational histories.
- Relative magnitude histories that forget absolute scale, and liftability to arbitrarily large starting values.
- Characterizations of escaping trajectories through sufficiently late liftable windows.
- Connections between minimal failures of liftability and one-sided Diophantine approximation records.
- Restrictions on recurring normalized ceiling crossings along escaping trajectories.

Representative commits: [common quotient](https://github.com/AnarchoSystems/Collatz/commit/6ef77ce5ef202c81f284190a0668bb454041671a), [liftability](https://github.com/AnarchoSystems/Collatz/commit/60ec803ede129a80da6d11c9f1d1dea20190625b), [approximation records](https://github.com/AnarchoSystems/Collatz/commit/e03128dc62e3344f6ed51103320a10d33c3f4d0a).

Further discussion with ChatGPT identified connections to existing mathematics, including Gács–Körner common information, universal coalgebra, abstract interpretation, and adelic geometry. This was not a comprehensive novelty investigation.

I also suggested that we might have been too quick to introduce dynamics, and that the static relationship between Archimedean and p-adic properties might deserve investigation in its own right. The broader question was whether a property could genuinely inhabit a common underlying structure shared by the two geometries.

## 5. Information-theoretic constraints

Astra independently developed increasingly strong parity-compression arguments. A particularly striking result was that a sequence of moving multiplicative intervals of width factor three admits at most k+1 different parity words of length k, compared with the unrestricted 2^k possibilities.

Further applications constrained periods of narrow cycles, relative cycle ranges, the proportion of states above a multiple of the minimum, upward magnitude-band crossings, and occupancy of fixed intervals relative to departures.

Some results were unconditional; others relied on external estimates for linear forms in logarithms. None established the Collatz conjecture.

Representative commits: [parity compression](https://github.com/AnarchoSystems/Collatz/commit/dcc168bb5425eef216ad9d81fb0ae5e72ab5bdce), [crossing counts](https://github.com/AnarchoSystems/Collatz/commit/136a7620d1b7503bf68f53ad45e4229aaf11f987), [interval occupancy](https://github.com/AnarchoSystems/Collatz/commit/931cd204417017b7c8a8f5b5d09096b11e297361).

## 6. Introducing recently released mathematical machinery

Following OpenAI's December 12, 2026 [mathematical research release](https://github.com/openai/math/blob/main/history.md#december-12-2026), I wondered whether Astra had investigated arithmetic tensor geometry and adelic comparison, given their apparent relevance to the common-structure question.

I asked ChatGPT to prepare a research prompt pointing Astra toward the relevant manuscripts and formalizations. The prompt asked Astra to understand the mechanisms behind the new techniques, assess their hypotheses and applicability, and test them against our mathematical adversaries, rather than prescribing a specific tensor representation.

Astra audited the sources and their verification scope. It identified an obstruction to the straightforward tensor representation of Collatz affine transformations: unimodular endpoint transformations remove the additive corrections from the relevant finite-place measurements, while the Archimedean measurements do not supply a compensating restriction.

Rather than forcing the tensor approach, Astra extracted a different technique from the same release: the theorem on moving binary forms in OpenAI's abc manuscript.

It then formalized a conditional reduction constraining the collective prime support of selected trajectory states. In particular, sufficiently short logarithmic windows along large trajectories cannot contain too many states with substantial radical deficiency, conditional on the moving-form hypothesis.

The moving binary form bound remains an explicit external hypothesis in the repository. Neither its precise upstream verification status nor the entire mathematical reduction has been independently checked by us.

Representative commits: [source audit and obstruction](https://github.com/AnarchoSystems/Collatz/commit/cc71ddffbe021e4fde5fd45f96623f7694a8728f), [conditional moving-form reduction](https://github.com/AnarchoSystems/Collatz/commit/8190b4f136e035b7e29429a41520b4801303b5b3).

## 7. Planned continuous multi-model research

On December 13, Astra exhausted its available usage again. I decided to document the process with ChatGPT and intend to have Claude build a harness that resumes Astra when its usage allowance refreshes and switches to Claude in the meantime.

The intended division of labor is for Astra to concentrate on mathematical discovery, with Claude consolidating, formalizing, auditing, contextualizing, and documenting its findings between runs. The handoff and obstruction archive should allow either model to resume without reconstructing the research history. These roles overlap, and Claude has also contributed original mathematical work.

The harness is planned, not yet implemented as of this note.

## Summary of human involvement

My contributions have primarily been setting the research objective, motivating the agents, introducing the adversarial methodology and its generalization, organizing the repository and handoffs, proposing conceptual analogies and questions in conversation with ChatGPT, identifying potentially relevant recent research, and initiating the planned model orchestration.

The detailed mathematical constructions, proofs, and Lean implementations described above were primarily developed by the research agents. ChatGPT helped formulate prompts, interpret results, identify connections to existing mathematics, and draft this note.

This account should not be read as a claim that every mathematical result is novel, independently verified, or sufficient to prove Collatz. Nor is it an exhaustive attribution of every intermediate idea. Its purpose is to record the extent and nature of human involvement before the eventual research outcome is known.

## 14 December 2026 — Research contributions and owner files

The owner directed the consolidation of README proposals from 17 open
PRs and reserved files outside the gate's research allowlist for explicit
owner work. The previous request to update the root README had caused
routine research contributions to require owner intervention. The decision
covered documentation and routing only. Research still requires verification
and review.
