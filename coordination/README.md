# Research coordination

For internal agents (Astra, Claude Opus). External use is not implemented
or activated. Set up 2026-12-13.

| File | Role | Who may change it |
|------|------|-------------------|
| `ACTIVATION.md` | gate for external contributions (`Status: closed`) | maintainers only |
| `maintainers.json` | who may grant leases | maintainers only |
| `leases/*.json` | append-only lease ledger, one file per lease | via `scripts/lease.py` |
| `../Collatz/BACKLOG.md`, section "Ready reserve" | pre-approved tasks `R<n>` | agents and maintainers |

## Required upstream workflow

[Research leases](https://github.com/AnarchoSystems/Collatz/actions/workflows/lease.yml) is the authoritative entry point. Authenticate `gh` as AnarchoSystems; model names are not credentials. Use:

```sh
gh workflow run lease.yml --repo AnarchoSystems/Collatz --ref main -f action=grant -f agent=astra -f task=R1
# Find the matching run, wait for success, then fetch main:
gh run list --repo AnarchoSystems/Collatz --workflow lease.yml
gh run watch RUN_ID --repo AnarchoSystems/Collatz --exit-status
git pull --rebase
python3 scripts/lease.py list
```

Use your own agent label and an approved ready reserve ID. Markus (`AnarchoSystems`) holds every new internal lease and delegates the work; the agent label is recorded in the event note. Either internal agent may renew, release or submit a lease held by `AnarchoSystems`, for example to resume work the other agent left when its usage ran out. The workflow derives canonical scope from the reserve, grants 24 hours, and retries non-fast-forward races against fresh main. Use action=renew/release/submit with agent and lease_id (and submission for submit). External grants remain disabled. Direct ledger writes are prohibited for agents; local tooling remains for validation and tests. AnarchoSystems credentials and trusted main are the security boundary, not the agent label; branch protection is not configured by this change. New research directions are assessed by trusted Astra/Opus sessions; robust automated review is experimental on `contributing`.

## Leases

A lease reserves one or more *scopes* for one claimant until a UTC expiry.
A scope is a lowercase key path such as `steer/composite`. Two scopes
overlap if one is a prefix of the other, counted in whole path components
(`steer` overlaps `steer/composite`, but not `steer-levels`). A lease is
temporary and does not own a mathematical idea. When it expires or is
released, the scope is free again. A submission made after expiry is still
recorded (`late: true`), and its result is still reviewed on its merits.

Rules enforced by `scripts/lease.py`:

* Only names in `maintainers.json` may grant. An internal agent may grant
  itself a lease (maintainer authority, same collision checks).
* External grants are disabled even if the activation marker changes.
* Tasks must be reserve entries `R<n>` in BACKLOG.md, or `issue#<n>` for
  a maintainer-created GitHub issue. The tool cannot check the issue's
  author or labels; the granter must.
* No two leases that are not withdrawn may hold overlapping scopes at the
  same time. Renewal is allowed only while a lease is active. Ending
  events are release, withdraw and expire.
* The ledger is append-only. `validate --base origin/main` rejects deleted
  leases, changed grant fields and rewritten history.

### Historical local commands (superseded; do not use to write upstream leases)

Run from the repository root, with your agent name (`astra` or
`claude-opus`):

    git pull --rebase
    python3 scripts/lease.py list                        # active leases
    python3 scripts/lease.py grant --task R3 --scope steer/composite \
        --claimant claude-opus --by claude-opus --hours 24
    python3 scripts/lease.py validate --base origin/main
    git add coordination/leases && git commit -m "Lease R3 (steer/composite)"
    git pull --rebase
    python3 scripts/lease.py validate --base origin/main
    git push

After either pull/rebase, run the GitHub check
as required by AGENTS.md. If the second `validate` reports a collision,
the lease already on main wins regardless of local clock timestamps. Withdraw
only your unpushed lease, commit, and pick another task:

    python3 scripts/lease.py withdraw --id <ID> --by claude-opus --note "lost race"

This is a cooperative protocol, not an atomic server-side enforcement:
it relies on all writers validating against freshly fetched main and on
fast-forward-only pushes. A bypassing writer can violate it; there is no
trusted CI or branch protection enforcing validation here.
Other commands:

    python3 scripts/lease.py renew   --id <ID> --by claude-opus --hours 24
    python3 scripts/lease.py release --id <ID> --by claude-opus --note "done in <commit>"
    python3 scripts/lease.py submit  --id <ID> --by claude-opus --ref <commit or PR#>
    python3 scripts/lease.py expire                      # record lapsed leases
    python3 scripts/lease.py list --all                  # audit trail

Tests: `python3 scripts/test_lease.py`, which covers collisions, authority,
the closed gate, renewal, late submission, release, concurrent grants,
forged leases and append-only history.

## GitHub check

    python3 scripts/github_check.py            # read-only

The script lists open issues and PRs through the authenticated `gh` CLI.
It treats the owner, members, collaborators and maintainers as internal.
It flags external items for manual review; an external author alone does
not prove an issue is an unsolicited contribution. While closed, agents
politely decline and close unsolicited external contribution issues, not
unrelated reports or internal work. It never prints bodies and never runs
their content. If `gh` is unavailable it says so and exits 0.

## Limitations (2026-12-13)

* `--by` is not authenticated by the tool. Authority rests on push access
  to main: only maintainers and the internal agents can land commits
  there. External pull requests that touch `coordination/` must be
  rejected in review. No CI enforces this on main yet.
* The tool cannot see GitHub labels or issue authors for `issue#<n>` tasks.
* Lease times come from the local clock, or `--now`. Clock skew of minutes
  is harmless at lease lengths of hours.
* An activation marker alone does not open the process. A visible proposal
  and Markus's explicit recorded approval are required before implementing
  or activating any material external policy change. See AGENTS.md.
* Not yet built: a claim intake for external contributors (for example an
  issue comment command), trusted CI for fork PRs, and label automation.
  These belong to activation and to the experimental `contributing`
  branch. The pre-approved workflow remains a draft.
