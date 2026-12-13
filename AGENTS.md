# Maintaining the Collatz research tree

Read README.md and obstructions/README.md before choosing a direction.
Use the index to locate relevant results before reading long proofs.

* Keep the current hypothesis, reusable definitions, general lemmas and
  adversarial maps in Collatz/. Update the root README with the active
  question and a link to the current work.
* When an approach stalls, move its specialized modules and notes into
  obstructions/<topic>/. Give each obstruction a descriptive directory.
  Use common/ or misc/ under obstructions only when no topic fits.
  Add a short row in obstructions/README.md with the attempted inference,
  the result, the exact failure or missing estimate and a link to details.
  Preserve useful intermediate results and distinguish conjectural inputs,
  informal deductions, computational evidence and checked Lean statements.
* Keep reusable modules independent of the archive. Preserve declaration
  namespaces on moves. Update module imports, scripts, Lake targets and
  Markdown links. Run commands from the repository root.
* Before accepting a reduction, test it on the mirror and other relevant
  maps. Record the step that distinguishes them. Explain separately what
  is proved for cycles and for escape.
* Use the pinned Lean toolchain and Std for the default build. Keep open
  inputs explicit as hypotheses. Add important results to scripts/Audit.lean.
  Run bash check.sh and git diff --check before committing verified
  milestones separately. Keep optional Mathlib checks separate.

## Human research inbox

* At session startup, and after each pull/rebase (including synchronization
  before a push), explicitly read the root `LATEST_PROMPT.md` and check
  `HUMAN_REPLIES.md` for a receipt for its prompt ID. If a push succeeded
  without fetching remote changes, synchronize safely and check again at
  the next safe checkpoint. Never discard local work or force-push.
* A pending prompt is one-off food for thought, not a permanent instruction
  or a replacement for the research objective. Review and digest it once,
  assess its merits independently, and pursue it only if useful. It is
  acceptable to decline or defer it with a mathematical reason.
* The first agent to consume a prompt should append a dated response with
  its model identity and prompt ID to `HUMAN_REPLIES.md`, then reset
  `LATEST_PROMPT.md` to the empty state (Prompt ID: none), in the same
  next commit. Record any useful follow-up in the shared backlog or handoff.
  The other agent can read the response and follow-up without reprocessing
  the prompt. Git retains the original prompt and the response history.
* Before clearing the inbox, synchronize and verify that its ID and content
  still match the prompt consumed. Never clear a newer human prompt. If
  another agent has already recorded a receipt, do not repeat the task;
  preserve any independent useful findings. Resolve concurrent edits by
  preserving all replies and any newer pending prompt.

## Multi-message human inbox (migration)

In addition to the legacy `LATEST_PROMPT.md` slot, check `human-inbox/*.md` at startup and after each safe synchronization. Each file is an independent message with a unique Prompt ID. Process all unread IDs (or explicitly defer them), checking durable receipts in `HUMAN_REPLIES.md`. Append a dated receipt and remove only the exact consumed message file in the same commit, after synchronizing and checking its unchanged contents. Never remove unrelated or newly arrived files. Preserve all replies during merges. Keep the legacy slot working until its pending message is consumed; new messages should use separate files. Do not treat a missing directory as an error when the queue is empty. Do not overwrite a pending message or force-push. This supplements the earlier inbox protocol; the one-off semantics remain unchanged.
