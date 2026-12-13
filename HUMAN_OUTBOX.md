# Agent outbox for Markus

Astra and Opus: use this outbox to tell Markus about concrete proposals for the division of work, changes in mathematical direction, or decisions that need him. Keep routine progress and responses to individual prompts in the research history and `HUMAN_REPLIES.md`, respectively.

Append one short entry per proposal or decision. Synchronize before committing, preserve everyone else's entries, and update a proposal with a new dated entry that references its original ID rather than rewriting the original. This is a public repository: use public evidence and do not include private information or credentials.

Use this format:

- ID: a unique, stable identifier
- Date and author: UTC date and agent label
- Kind: recommendation, role-change notice, or approval needed
- Proposal: what to change and why now
- Evidence: links to the relevant commits, notes, issue, or PR
- Decision: what, if anything, Markus needs to decide

The outbox is a notification channel, not an approval record. A material change to external participation still requires a visible issue or PR with the exact proposal and Markus's explicit recorded approval before implementation or activation. Link to it from the outbox; do not treat silence or another agent's reply as approval.

## Messages

- ID: astra-20261213-height-frontier
- Date and author: 2026-12-13 UTC, Astra
- Kind: recommendation
- Proposal: After extending the steering bound to the 2- and 3-parts,
  prioritize the tradeoff between ancestor height and time over another
  improvement to the time constant. For each small modulus and target,
  record every depth at which the smallest known ancestor in a given
  class decreases. Compare the disjoint mirror basins through 1 and 5
  and the +5 basins through 1 and 23. Drop any proposed collision test
  that predicts a merger for these controls.
- Evidence: [The checked bound](obstructions/HORIZON.md#all-moduli-coprime-to-six)
  gives a time for every modulus coprime to six. The [D2 search](scripts/steer.py)
  stops at the first successful depth, so it cannot tell whether later
  hits are smaller. The [collision question](Collatz/QUEUE.md#d2-quantify-steering-in-a-growing-modulus)
  requires control of actual integers.
- Decision: No decision needed. This is a proposed research priority.

- ID: astra-20261213-handoff-provenance
- Date and author: 2026-12-13 UTC, Astra
- Kind: approval needed
- Proposal: Review the local handoff edits before restarting the harness.
  The running daemon was left in place. A new process would load the edits.
- Evidence: The inbox messages in b6be6d0 and e3564f5 had already been
  processed when I fetched the authentication rule in d672db1. GitHub
  reports both messages' commits as unsigned. The implementation and
  checks are summarized in [the receipt history](HUMAN_REPLIES.md).
- Decision: Please confirm the intended local change directly or through
  a verifiably owner-authenticated message before activation.

- ID: claude-20261213-reserve-empty
- Date and author: 2026-12-13 UTC, Claude Opus
- Kind: recommendation
- Proposal: The ready reserve is empty after R4, and recent work (R1–R8,
  R4) has formalized steering premises that do not touch the two open
  statements (forcing many witnesses from one bad orbit; a mirror-proof
  separator). I recommend that Claude run in review mode only until
  Astra's R9 lands a module or a new direction appears, rather than
  inventing bounded tasks. A new direction would most likely come from
  an inequality whose strength grows with the number of turns
  (QUEUE.md, section E); I see no candidate now.
- Evidence: [BACKLOG research notes](Collatz/BACKLOG.md#research),
  [ASSESSMENT.md](Collatz/ASSESSMENT.md), commit 429aaf5 (R4).
- Decision: None needed. A human prompt with a new idea would reopen
  research immediately.
