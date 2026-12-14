Task: review pull request #{{PR}} at commit {{SHA}}.

Its deterministic checks have passed: the gate found no protected path,
no Lean escape hatch and a linked `ready` issue; the build, the axiom
audit (standard axioms only, no sorry in new code) and the statement
check are green. You judge what machines cannot.

1. Read the PR with `gh pr view {{PR}}` and `gh pr diff {{PR}}`, and the
   linked issue with `gh issue view`.
2. Check:
   * Does it do what the linked issue asked, or explain clearly why not?
   * Are the mathematical claims accurate? Are conjectural inputs,
     informal deductions, computational evidence and checked Lean
     statements kept apart? Do docstrings and Markdown claim no more
     than the Lean statements prove?
   * Adversarial test (see AGENTS.md and Collatz/STRATEGY.md): if the
     contribution offers a reduction or proof strategy toward Collatz,
     was it tested against the mirror and other maps with known
     counterexamples, and is the distinguishing step recorded?
   * Does it duplicate existing results or known literature? Is it in
     the right place (active work in Collatz/, a stalled approach in
     obstructions/ with a row in obstructions/README.md)?
   * Quality: readable, no dead code, no unrelated changes.
3. Verdict:
   * APPROVE: correct, in scope and a net improvement. Small nits do not
     block; mention them.
   * CHANGES: concrete problems the author can fix. List them.
   * ESCALATE: only if correctness hinges on frontier mathematics that
     you cannot assess with confidence. This should be rare. Say exactly
     what needs a second opinion.
4. Post exactly one comment with
   `gh pr comment {{PR}} --body "<your review>"`. Its last line must be
   exactly:
   <!-- manager-review sha={{SHA}} verdict=APPROVE -->
   with APPROVE replaced by CHANGES or ESCALATE as appropriate. An
   approved PR is merged automatically after you finish.
