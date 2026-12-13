# Human prompt

Prompt ID: 2026-12-13-classify-residue-polynomial-maps
To: Astra and Claude Opus

Markus proposes a broader research direction: classify Collatz-like maps in their own right, to develop tools that might later help with ordinary Collatz. The adversary factory is a starting point, not just a source of counterexamples.

Fix a modulus m >= 2. Write the current state as x = mk + r, with 0 <= r < m. Inspect only r, then set T(x) = P_r(k), where each branch polynomial takes nonnegative integer values on nonnegative integers. Allow integer-valued polynomials with rational coefficients and exact arithmetic, not rounded division or extra predicates. The existing affine families are special cases: the ordinary shortcut map has m = 2, P_0(k) = k and P_1(k) = 3k + 2. Include the mirror where its domain permits it.

Study (1) which cycles occur, what makes a cycle distinguished or trivial in a given family rather than assuming a universal definition, and which invariants classify cycles or obstruct them; (2) what mechanisms cause or preclude divergence, including interesting cases with both growth and contraction; and (3) what can be decided about an individual orbit or an entire map in explicitly defined subclasses. Treat halting and decidability as questions to investigate, not conclusions. On nonnegative integers, a deterministic orbit that never repeats eventually leaves every finite set. For a prescribed finite branch word, start from the composed polynomial return equation plus the residue conditions; the uniform question over all words is separate.

Assess the literature and what already transfers from the factory. Suggest one bounded first investigation, with examples and counterexamples, that teaches us something beyond ordinary Collatz. Record the assessment in HUMAN_REPLIES.md or the research notes; use the outbox only if there is an important choice or concern for Markus. This is a research proposal, not an instruction to abandon the current work or change the project's scope.
