# Human prompt

Prompt ID: 2026-12-13-harness-usage-handoff
To: Astra

Markus asks you to update the shared research harness itself. When the harness detects confirmed usage exhaustion for the current agent, without needing another model call:

1. Record task, lease, agent and branch. Stash the working state, including staged, unstaged and relevant untracked research files, but no credentials or unrelated files.
2. Make a clean handoff commit saying the agent went to sleep because its usage ran out and where to resume. Use the handoff log by default; the outbox is also fine, especially if recovery needs Markus. Keep unfinished research out of this commit.
3. Restore the saved changes for the next eligible agent and verify them before resuming. Prefer stash apply with verification rather than dropping the only backup; on conflict, preserve it and report. If the next agent runs in another checkout, a local stash is not enough: use a durable handoff accessible there. Respect the existing lease and authorization rules; do not silently take over an active lease under a different identity.

Distinguish quota exhaustion from transient errors. Do not spend time building a quota-exhaustion simulation or make it a prerequisite; verify work is preserved and restored as part of the handoff itself. Record receipt and implementation result in HUMAN_REPLIES.md. If the harness is outside the checkout or unavailable to edit, report the exact blocker instead of substituting a research-repo change.
