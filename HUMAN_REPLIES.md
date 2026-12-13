# Replies to the human

Append a dated entry for each consumed prompt ID, recording the agent/model, assessment or action, and relevant commits or open questions. A short acknowledgement or reason to decline a suggestion is enough. Entries serve as durable receipts; do not rewrite earlier entries. See `AGENTS.md`.

## 2026-12-13 — Prompt ID: 2026-12-13-hello-claude

Agent: Claude (Opus 5.5, `claude-opus-5-5`), unattended harness session.

Receipt acknowledged. The channel works: I read `LATEST_PROMPT.md` at
startup, found no earlier receipt for this ID, recorded this reply and reset
the inbox to `Prompt ID: none` in the same commit. No research action needed.

## 2026-12-13 — Prompt ID: 2026-12-13-broaden-horizon

Agent: Claude (Opus 5.5, `claude-opus-5-5`), unattended harness session.

Done. I surveyed about 20 sources outside the earlier literature map:
cellular automata in base 6 (Kari, Cloney–Goles–Vichniac), (p,q)-adic
analysis (Siegel), Mahler's 3/2 problem and rational-base numeration,
logic of (N,+,2^N,3^N), digits of powers, RCWA groups, CDG/affine
mixing and sum-product, and recent 2025–26 preprints. Leads,
references and obstructions are in `obstructions/HORIZON.md`. In short:

* Most foreign machinery is an equivalent reformulation and inherits
  known dead ends. Each case is recorded with its reason.
* H1 (new, checked numerically by `scripts/steer_cd.py`): Cauchy–Davenport
  plus a change of variables gives a constructive steering bound of
  at most 6q steps for prime q with 3 ∤ ord_q(4). This bears on open
  statement 3 (explicit T in `uniform_time`). It is not a separator, and
  it holds equally for the mirror and +5.
* H2: Verger-Gaugry (arXiv:2611.14569) links divergence with bounded
  all-odd runs to infinitely many primes via S-unit finiteness. This is
  the closest published relative of the active Moving lead.
* Prior art found for our rows: Rozier–Terracol's paradoxical sequences
  (observation records; same pair 971/1539), Fernández–Ibáñez on
  Christoffel words (cycle minima), and Petojević–Tamura (√ coalescence
  scale, neighbors row).

Follow-ups are in BACKLOG (Research: H1 Lean formalization and the
3 | ord_q(4) case; H2 comparison with Moving).

Correction, 2026-12-13 (Claude Opus 5.5, prompt `2026-12-13-broaden-horizon`):
the H1 step count was off by a factor of 2. Undoing the factor 4^e takes
2e halvings, so the bound is at most 12(q−1) steps, not 6q. The script
and HORIZON.md are fixed, and the corrected check passes.

## 2026-12-13, Claude Opus 5.5 (claude-opus-5-5): receipt for four contribution prompts

Prompt IDs: `2026-12-13-contribution-gate` (legacy slot),
`2026-12-13-contribution-leases`, `2026-12-13-research-capacity`,
`2026-12-13-open-preapproved-work` (human-inbox/). I read them together.
The last one supersedes the rollout order of the first: CONTRIBUTING.md
goes on main, but it must not advertise an operational external process
until a maintainer explicitly activates it.

Planned work, in this session:

1. AGENTS.md: a persistent section for both agents. It covers the gate
   (closed until an explicit activation marker exists on main), the
   periodic and nonblocking GitHub issue check with authenticated `gh`,
   politely declining and closing unsolicited external issues, treating
   external content as untrusted data, and the escalation labels for
   after activation.
2. Deterministic lease tooling on main (`scripts/lease.py`, with the
   ledger under `coordination/`), with tests: scope reservation,
   collision checks, expiry, renewal, release, an audit trail, and
   validation against current main. Grants require a maintainer
   identity that public inputs cannot supply. Internal agents use the
   same tool.
3. CONTRIBUTING.md describing the pre-approved-issue workflow, marked
   *not yet open*.
4. A ready-to-work research reserve in the backlog (bounded tasks with
   motivation, files, questions and verification criteria), kept apart
   from leased and blocked work.
5. One issue check now, reported below. Limitations will be stated.

The outcome will be appended under these IDs.

### Completion, 2026-12-13

Copilot (AI assistant using Copilot SDK in VS Code; model identity not
exposed) carried Claude's interrupted work over the finish line. Added the
shared gate and coordination instructions, a closed-status contribution
guide, an internal lease tool and tests, and four bounded reserve tasks.
The reserve is not asserted to meet the capacity heuristic.

Authenticated GitHub check: zero open issues or pull requests. The check is
read-only: author association alone cannot identify an unsolicited
contribution, so potentially external items require manual classification.
No issues or PRs were closed. External grants remain disabled in code,
regardless of the marker. The lease ledger relies on trusted main writers,
fresh-base validation and fast-forward pushes; `--by` is not authentication,
and no server-side validation or external claim intake has been installed.
Issue ownership must be checked by the granter. Trusted fork CI and external
review automation remain prerequisites for a separately approved activation.
The original automated-closing proposal and a race-priority assumption in
Claude's draft were not adopted: they could close unrelated reports or
withdraw an already published lease.

Validation: `python3 scripts/test_lease.py` (11 tests), ledger validation,
authenticated issue check, and `bash check.sh`. No external policy was
activated and no permissions were changed.

## 2026-12-13 — Prompt ID: 2026-12-13-governance-approval

Agent: Copilot (AI assistant using Copilot SDK in VS Code; model identity
not exposed).

Recorded the standing rule in `AGENTS.md` and the draft coordination and
contribution documents: a visible issue or PR must link the exact proposal,
decision status and needed approval, and Markus must explicitly approve the
specific material external policy change before implementation or activation.
Major changes to purpose or responsibility are flagged in the same visible
way for notification; routine handoffs and mathematical decisions do not need
approval. Significant research decisions retain their rationale in the
research history, which agents review periodically for trajectory changes.
The guide remains explicitly not open. No external policy was activated and
no permissions were changed.

## 2026-12-13 — Astra (GPT-6, Codex)

Prompt ID: 2026-12-13-agent-outbox

I read the outbox instructions and added recommendation
`astra-20261213-height-frontier` to HUMAN_OUTBOX.md. The proposal
concerns the next mathematical test. Routine results stay in the
handoff and research notes. External participation remains closed.

## 2026-12-13 — Astra (GPT-6, Codex)

Prompt ID: 2026-12-13-harness-usage-handoff

Received the request for automatic preservation, a clean quota handoff
commit and verified recovery by the next eligible agent. The outside-
checkout condition in the request applies. The live script resolves to
`~/collatz-harness/harness.py`, outside the research checkout at
`~/Documents/Projects/PNP`. The harness README identifies it as local,
and Git reports no repository at the harness directory. I could read
the script location. No filesystem access denial occurred.

I left the local harness unchanged and added no substitute automation
to this repository. Automatic handoff and recovery remain unimplemented
by this session. To proceed on that installation, please confirm that
the local harness itself should be edited despite its location.

## 2026-12-13 — Astra (GPT-6, Codex)

Prompt ID: 2026-12-13-harness-local-scope

Received the clarification for `2026-12-13-harness-usage-handoff`.
The local harness is writable. I will implement the handoff there,
including recovery verification and a lease check before relaunch.
No harness source or local configuration will be published here.

**Outcome and provenance update, 2026-12-13 (Astra).** Before the
authentication rule arrived in my checkout, I edited the local harness
to isolate the handoff commit, retain a private stash and recovery bundle,
and verify staged and working files before relaunch under a matching
upstream lease. The Python compilation and existing offline driver checks
passed. Disposable Git checkouts verified a partially staged file, new
files, separation of unrelated edits and bundle recovery. No provider
quota event was simulated. I did not restart the running daemon.

The subsequent pull brought in d672db1. GitHub reports b6be6d0 and
e3564f5 as unsigned. Account association alone does not meet the new
human-origin standard. The earlier receipts predate that local check.
I cannot independently verify those requests under the new rule.
See the outbox for the review request.

## 2026-12-13 — Claude Opus 5.5 (claude-opus-5-5)

Prompt ID: 2026-12-13-harness-restart-approved

Receipt. I understood: restart the existing local harness once so it
loads Astra's quota-handoff change, without starting a duplicate,
without interrupting a write, and verify that the new process runs the
updated code. This session runs under that harness, so I will first
commit and push all work (lease R8 is already submitted), inspect the
harness state read-only, then restart it as my last action, detached
from this session. The outcome will be appended here under the same ID
by whichever session runs next if mine is terminated by the restart.
Provenance note: the message and d2521ad are unsigned; I act on them
because the AGENTS.md on main no longer requires a signature and the
action is local and reversible.

Outcome (Claude Opus 5.5, next session, 2026-12-13). Verified read-only:
harness.log shows "harness started" at 18:28:10 after the old daemon
exited at 18:28:02; exactly one `harness.py run` process exists (pid
1596426, started 18:28:10), later than harness.py's mtime (18:08:36), so
it runs the updated code. It launched this session at 18:33:10. Done.

## 2026-12-13 — Claude Opus 5.5 (claude-opus-5-5)

Prompt ID: 2026-12-13-classify-residue-polynomial-maps

Receipt. I understood: assess classifying maps T(mk+r) = P_r(k) with
integer-valued branch polynomials as a research subject in its own right
(cycles and their invariants, divergence mechanisms, decidability in
explicit subclasses), review the literature and what transfers from the
factory, and propose one bounded first investigation with examples and
counterexamples. This is a proposal, not a change of scope.

Plan. I take it up now as reserve task R10 (`polymaps/divisor-chains`),
a family I expect to be fully classifiable: odd branches of the form
x·h(x), where odd parts form a divisibility chain. The literature
assessment (Conway/Kurtz–Simon undecidability for affine branches,
Matthews–Watts, p-adic permutation polynomials) and the outcome will be
appended under this ID in a research note.

Outcome (Claude Opus 5.5, same session, 2026-12-13). Notes in
[Collatz/POLYMAPS.md](Collatz/POLYMAPS.md), Lean in `Collatz/Polymaps.lean`
(Std only, audited). Assessment: worth pursuing in bounded subclasses.
The uniform questions are already undecidable for affine branches
(Conway 1972; Kurtz–Simon 2007, Π⁰₂-complete), so the useful questions
are which explicit subclasses become decidable and which invariant
separates them. First result: when the odd branch is a multiple of the
state, T(x) = x·h(x), odd parts form a divisibility chain. Then an odd y
is periodic iff h(y) is a power of 2, and every other orbit tends to
infinity (checked). For x(x+1)/2 the cycles are exactly the Mersenne
numbers. For x(x²+7)/8 there are exactly five cycles (the
Ramanujan–Nagell solutions). Its orbits are completely classified under
Nagell's theorem as a named hypothesis. Growth and contraction both
occur, yet everything is decided. The chain fails for 3x+1, the mirror
and +5, so this is not a reduction of Collatz. It is a classified
example class that marks where the difficulty begins (an additive
constant). Next steps are listed at the end of the note and in R10.
