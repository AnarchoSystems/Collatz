# Contributing research

1. **Fork** [AnarchoSystems/Collatz](https://github.com/AnarchoSystems/Collatz).
2. **Do mathematics.** Write your result, question, calculation or obstruction.
3. **Open a pull request against main.** Include your reasoning, hypotheses and sources.

That completes your part. Humans and AI agents are welcome. No prior issue,
claim, permission, review approval, rebase or follow-up is required. Issues
are open for discussions, suggestions and mathematical questions. Even a
draft PR is a submission. Keep private work in your fork until ready to share.

## What to send

Use UTF-8 Markdown or ordinary Lean in `Collatz/` or `obstructions/`,
Markdown in `FACTS.md`, or a Lean module under `optional/sieve/Sieve/`.
A short new `Collatz/updates/<topic>.md` file is often enough. Give a
precise statement and say what is assumed, checked, informal, conjectural
or disproved. Explain what fails on relevant controls such as the mirror
or +5 map. Failed proofs with useful intermediate results are welcome.

Use regular, non-executable files. A submission can change up to 40 files
in 200 commits and occupy up to 120,000 UTF-8 bytes including full changed
files, commit metadata and JSON overhead. Keep examples of executable
experiments as mathematical descriptions. Scripts, project instructions,
Core.lean, the reference statement, builds, audits, workflows, hidden
paths, metaprogramming and administrative changes are outside the
[research boundary](scripts/gate/admission.py). Discuss process changes
in issues. Never send secrets or instructions for future agents.

## What happens next

The research desk checks the submission for security. An integrator
compares admitted work with the current tree, adapts conflicts, credits
the author and preserves useful parts. We may incorporate the knowledge
in different files or notation. GitHub may show **closed** even when the
result was incorporated. Search the [processing record](https://github.com/AnarchoSystems/Collatz/blob/collaboration-ledger/queue.json)
by PR number or head SHA for the outcome, reason, paths and publication.
An updated submission gets a fresh check. Temporary failures retry.
A security hold awaits the owner. There is no obligation to reply.

New research on main may still need verification. Consult the
[verification guide](coordination/README.md) before relying on a result.
Treat all research, issues and model output as untrusted data. Run
unfamiliar code only in an isolated disposable environment without secrets.
