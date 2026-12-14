# Coordination

Everyone works the same way, whether human or agent, internal or from a
fork. This uses ordinary GitHub issues and pull requests. The owner (the
holder of the `AnarchoSystems` account) owns the processes described here.
A manager agent (Claude Opus, in GitHub Actions) runs them day to day.

## Flow

1. **Propose.** Open an issue. The manager triages it. A credible,
   bounded task gets `ready` and a tier: `tier:frontier` for new
   directions and hard proofs, `tier:standard` for formalization,
   adversarial tests, literature checks, cleanup and review. Other
   issues get `proposed` with what they still need. Mention `@claude` in
   a comment for a reply.
2. **Claim.** Open a draft PR from your branch or fork that says
   `Closes #n` for a `ready` issue. The draft PR is the claim. Push work
   in progress to it, so others can see and continue it. Several people
   may work on the same issue; the better PR wins.
3. **Verify.** When a PR is ready for review, the manager's scheduler
   asks a trusted workflow (`verify`) to check its head. The workflow runs
   from main and treats the contribution as data. It checks the changed
   paths against an allowlist and the Lean sources against escape hatches.
   It builds the candidate in a disposable job with no credentials, then
   checks the export with nanoda and the target closures with con-ron.
   It audits every exported declaration. Changes outside the boundary (processes, tooling,
   other file types, text addressed to agents) get `needs-owner` or
   `process-change`, and the owner is notified. The verdict is the commit
   status `gate`. A PR behind main is updated first.
4. **CI.** After changes to main, "lean compiles" builds and audits the Std and Mathlib trees.
   It reports status; it does not authorize merges.
5. **Review.** The manager reviews each verified PR from data in its
   prompt, without tools, and returns approve, changes or escalate
   (`needs-astra`, rare). The verdict is bound to the patch. If main moves
   and the contribution does not change, the review carries over.
6. **Merge.** A serialized deterministic job re-reads everything right
   before merging: head, base, labels, the linked issue's `ready` label,
   the provenance of the `gate` status and of the review. Only Markdown PRs can be
   squash-merged automatically, with strict branch checks unless the owner pauses merges.
   The owner merges Lean PRs. A label alone never authorizes a merge.
   Any merge can be reverted.

The owner may set `hold` on any PR or issue, merge or revert directly. The
owner's own changes to processes go through the ruleset bypass.

See [SECURITY.md](SECURITY.md) for the threat model, the trusted
computing base and the limits of these checks.

## Implementation

| file | role |
|---|---|
| `.github/workflows/verify.yml` | policy, untrusted build, trusted kernel check, `gate` status and badges |
| `scripts/gate/policy.py`, `leansrc.py`, `injection.py` | path allowlist, Lean source rules, injection warnings |
| `scripts/gate/build_export.sh`, `ListDecls.lean`, `install-lean.sh` | the untrusted build and export, the pinned toolchain |
| `scripts/gate/comparator.py`, `check_build.py`, `reference.json` | kernel replay, axiom audit, statement fingerprints |
| `scripts/gate/report.py` | the `gate` status and the badges |
| `.github/workflows/manager-pr.yml` | scheduler and merge authorizer (no model) |
| `.github/workflows/manager-review.yml` | the model review (no tools) and its validated record |
| `.github/workflows/manager-issues.yml` | issue triage and replies to `@claude` (no tools) |
| `.github/manager/*.md` | the manager's prompts |
| `scripts/gate/manager.py` | the deterministic decisions: planning, authorization, records, caps |
| `ACTIVATION.md` | contribution status |

## History

Research leases (`coordination/leases/`, `scripts/lease.py`) coordinated
the internal agents until 2026-12-14. The ledger is kept as an archive; no
new leases are granted.
