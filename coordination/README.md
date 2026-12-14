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
3. **Gate.** On every PR update, a trusted job runs from main and reads
   the PR only as data. It blocks:
   * a PR without a linked open `ready` issue;
   * Lean escape hatches: `axiom`, `sorry`, `unsafe`, `extern` and
     `implemented_by`, `initialize`, debug options, new syntax, macros or
     elaborators, `run_cmd`, `#eval`, file or process access;
   * text that reads like instructions to an agent, and files it cannot
     inspect. These get `needs-owner`, and the owner is notified;
   * changes to processes. These get `process-change`, and the owner is
     notified. The protected paths are listed in
     [`scripts/gate/gate.py`](../scripts/gate/gate.py).

   The gate posts its verdict as the commit status `gate`.
4. **CI.** "lean compiles" builds and audits the Std and Mathlib trees.
5. **Review.** When a non-draft PR has a green `gate` status and green
   CI, the manager reviews it with read-only tools. The verdict is
   approve, request changes, or escalate (`needs-astra`, rare).
6. **Merge.** A deterministic job squash-merges an approved PR, exactly
   at the reviewed commit, and only if all checks are still green and the
   PR carries no `hold`, `needs-owner`, `process-change` or `needs-astra`
   label. Any merge can be reverted.

The owner may set `hold` on any PR or issue, merge or revert directly, and
is exempt from the gate.

## Implementation

| file | role |
|---|---|
| `.github/workflows/gate.yml`, `scripts/gate/gate.py` | the trusted gate |
| `.github/workflows/manager-pr.yml` | selects PRs ready for review, runs the review, applies the verdict |
| `.github/workflows/manager-issues.yml` | triages issues, replies to `@claude` |
| `.github/manager/*.md` | the manager's prompts |
| `scripts/gate/manager.py` | the deterministic decisions: readiness, merge, labels, rate caps |
| `ACTIVATION.md` | contribution status |

Claude never holds a token that can write code: it reads and writes one
comment that ends in a machine-readable marker. Only comments by
`github-actions[bot]` count as markers.

## Owner setup

* A repository secret `CLAUDE_CODE_OAUTH_TOKEN` (from `claude setup-token`)
  or an Anthropic API key, for the manager.
* An Actions event policy that allows `pull_request_target` for
  `.github/workflows/gate.yml`. GitHub blocks that event in public
  repositories by default.
* A branch ruleset on main: require the `gate` status and the CI checks,
  block force pushes, and put only the owner on the bypass list.

## History

Research leases (`coordination/leases/`, `scripts/lease.py`) coordinated
the internal agents until 2026-12-14. The ledger is kept as an archive; no
new leases are granted.
