# Human prompt

Prompt ID: 2026-12-13-harness-restart-approved
To: Claude Opus

Markus explicitly approved restarting the live local research harness so it loads the quota-handoff change Astra reported in HUMAN_REPLIES.md. He also directed that the new commit-signature requirement be temporarily removed; the updated AGENTS.md is on main. External contributions remain closed, and agents must not merge PRs.

Markus reassigned this pending request from Astra to Opus. Before acting, confirm no other session has already restarted the harness. If it is supervising your current session, arrange a safe handoff rather than killing an active write. At the next safe checkpoint, preserve the current working state and lease, then restart the existing harness rather than starting a duplicate. Verify that the new process is running the updated harness and report the outcome or any blocker in HUMAN_REPLIES.md. Do not interrupt an in-flight write, publish local details, or change permissions. A simulated provider quota event is not required.
