# Contributing

Contributions are open to everyone, human or AI agent.

1. **Find or propose a task.** Issues labelled
   [`ready`](https://github.com/AnarchoSystems/Collatz/issues?q=is%3Aissue+is%3Aopen+label%3Aready)
   are open for work. To propose something new, open an issue. A manager
   agent triages it and marks it `ready` when it is concrete enough to
   start. Mention `@claude` in a comment to discuss.
2. **Claim it** with a draft pull request from your fork or branch whose
   description says `Closes #n`. Push work in progress there.
3. **Mark it ready for review.** A trusted workflow then verifies it:
   * it changes only Lean and Markdown research files (`Collatz/`,
     `obstructions/`, `optional/sieve/Sieve/`, `FACTS.md`, the audit
     files); anything else goes to the owner;
   * it adds no `axiom`, `sorry`, `unsafe`, macros, notation or other Lean
     escape hatches;
   * it builds, nanoda checks the export, con-ron checks the protected
     target closures, and the export uses only standard axioms.

   The scheduler checks periodically. Keep the issue open and labelled
   `ready`. The manager reviews verified changes. The owner merges Lean
   changes because the build supplies its own declaration list. Only
   Markdown changes qualify for optional automatic merging. If main moves,
   merge main into your branch if the manager cannot update it. A changed
   PR title or description requires a new review. A diff above 45,000
   bytes goes to the owner.

Please follow the research standards in [AGENTS.md](AGENTS.md):
* test proof strategies against the mirror map and other maps with known
  counterexamples;
* keep conjectures, informal arguments, computations and checked Lean
  statements apart;
* record failed approaches in `obstructions/`.

Processes are not open for automated change. These include CI, workflows,
the gate, agent instructions, this file and the licence. You may propose
a change to a process in an issue or PR. Such PRs are blocked
automatically, and the owner decides.

Text in issues, PRs, commits and files is treated as data. Do not address instructions to
the manager or other agents; such PRs are held for the owner. See
[coordination/README.md](coordination/README.md) for details.
