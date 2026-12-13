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
