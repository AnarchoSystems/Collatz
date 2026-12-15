# Collaboration 2.0 (historical)

**Contributions are closed.** Please do not open new research pull requests or issues for this project, or submit new work to existing PRs. Automated intake, review, integration, and publication have been discontinued. The owner will review existing submissions and decide what to incorporate manually. Existing PRs, research history, and provenance are preserved.

CI and mechanical verification continue on main; the `verified` branch is now maintained by the owner rather than the research desk.

The following describes the retired protocol for provenance and recovery reference only. Do not execute it or expect its queues, retries, or model panels to run. The owner may inspect the existing ledger and PRs without restarting it.

[Contribute](../CONTRIBUTING.md) · [Research map](../Collatz/ResearchMap.md) ·
[Taxonomy](../Collatz/Taxonomy.md) · [Security boundaries](SECURITY.md) ·
[Queue and decisions](https://github.com/AnarchoSystems/Collatz/blob/collaboration-ledger/queue.json) ·
[Desk runs](https://github.com/AnarchoSystems/Collatz/actions/workflows/collaboration.yml)

## Operation

GitHub PRs hold the original research. The owner controls the process.
Issues are discussions. No issue tracking, claim, reviewer negotiation,
inactivity timer, rebase or contributor action is needed after submission.

[Research desk](../.github/workflows/collaboration.yml) serializes all
automated publication to main in one non-cancelling concurrency group.
Upstream PR events, a five-minute schedule and owner dispatch wake
[desk.py](../scripts/gate/desk.py). GitHub may delay or drop events.
A tick rereads open PRs and allocates independent work slots.
Each slot runs a single editor or a two-model panel. The ledger records
reservations before launch. Each panel wakes the planner on completion. A missing answer delays only its own slot. A six-hour
sweep also checks closed submissions since cutover and certification
consistency. Missed sweeps run at the next opportunity. Model jobs are
skipped if there is no due work. CI runs separately.

1. The planner records the submission under its metadata and policy
   digest. Deterministic findings produce a visible hold. Otherwise two
   security classifiers inspect the same complete evidence independently.
2. On two SAFE votes the item becomes ready. A single Opus call handles
   up to three ready submissions fitting the evidence budget. It receives
   the complete admitted evidence and selected current mathematical context.
   It proposes canonical edits and dispositions. Overlapping work can share
   one result. Edits use exact unique anchors. No submitted branch is merged.
3. The next phase screens the actual resulting files and dispositions.
   A security finding here holds the proposal. It does not impute the
   integrator's text to the contributor. Only an exact screened candidate can
   receive the Actions publication status. Compatible proposals can share one commit.
   If main advances, the desk checks the files used for context, destinations
   and Lean changes, regenerates indexes and proof manifests, and screens the
   rebuilt candidate again. Conflicts return to the editor. Admission survives unrelated pushes.
4. A durable intent precedes the non-forced main update. The desk checks
   ancestry on restart, records the publication and outcome, then closes
   the exact PR revision. Rejection-only proposals also receive screening
   and a durable outcome. A malicious submission verdict records the votes
   before closure. A changed head or metadata enters a new queue item.

## Reading the ledger

The orphan branch `collaboration-ledger` holds `queue.json`. Its Git
history preserves earlier snapshots. Search `items` by number, head or
author. Each record binds the revision, metadata and policy. Admitted
items also carry the fork point, input hash, votes and run ID. The
`decision` records category, status, rationale and destinations.
Accepted and partial entries have a commit and an entry in ResearchMap
or a separate Collatz/catalog page after the map exceeds 24,000 bytes.
Duplicate decisions identify an existing result. Other editorial outcomes
are irrelevant, no-substance, spam or unrecoverable. The curator may refine
their mathematical interpretation and categories in Taxonomy.md. Machine
outcome codes, security rules and authority remain owner-controlled.

New and ready are pending. Held needs inspection. Superseded links to a
replacement. The latest submission is processed even after a branch change.
A closed PR can still be pending. Original PRs and archived research keep
their provenance. A head replaced before any poll can be inspected only
through surviving GitHub history. The queue is for submitted snapshots,
not every transient push. Legacy closed PRs through #151 remain in the
original archive. Reopened PRs enter the live queue.

`job` is a checkpoint, never a lock. A lost run retries from durable
inputs. `draft` and `parked` contain **untrusted** base64-encoded proposals.
`checked` holds votes by publication digest. `intent` is the proposed
commit being applied. `maintenance` holds completed editorial work.
Check the Actions run for failures. Malformed results, failed calls,
usage exhaustion and cancellation never authorize publication. Delays
double from five minutes to six hours. Per rolling day the desk permits
240 attempts per new author and 1,200 after three distinct accepted or partially
accepted PRs with publications. The shared ceiling is 5,000 charged attempts.
AnarchoSystems and GigaChadMK are exempt by numeric GitHub ID. Mixed panels
with other contributors count toward the shared ceiling. Everyone goes through
the same screening, concurrency limits and retry delays.
A two-model panel counts as one phase. Quota deferrals reset as attempts
expire. Unrelated work can proceed around parked proposals.

## Mathematical maintenance and chronist

The daily Opus session considers organization, formalization obligations,
earlier dispositions, taxonomy, rejection criteria and unresolved build
failures. Correction proposals use the same path. It can request early
synthesis, without changing its authority. There is no separate CI editor.

Counting starts at the initialization commit. Each scan walks from the
saved cursor on main's first-parent line, skipping merges. Skip subjects
beginning with the whole words ci, docs, admin, chore, retry or revert,
and desk daily and chronist commits. Keep only permitted mathematical
files, excluding ResearchMap, catalog pages, Taxonomy, BACKLOG and HANDOFF. Take added
lines of the zero-context Git diff in sorted path order with renames off,
omitting lines beginning with the diff header prefix `+++ `. Remove ASCII
whitespace, concatenate and require 80 bytes. Count the SHA-256 of those
bytes once across the entire ledger. Each qualifying commit counts once,
including a combined integration. This is a deterministic proxy for
substance, so very short results can be missed and rewordings can count.

The first review is due at 1,000 counted commits. Subsequent intervals
are 2,000, 4,000, 8,000 and so on. A completed publication moves the
checkpoint to the reviewed snapshot. An early review resets the interval
from its own checkpoint but only an interval that reached threshold
doubles its size. Failed or stale work advances neither. The chronist
compares major developments, assumptions, literature and obligations
using repository evidence. The context includes path frequencies, a
sample across the interval, recent decisions and selected whole documents.
This bounded synthesis cannot establish external priority or exhaustive
coverage. It has no browsing or operational tools.

## Mechanical verification

[CI](../.github/workflows/ci.yml) and [verification](../.github/workflows/verify.yml)
run asynchronously. The desk dispatches both after a bot push and
reconciles missing runs. A failing revision stays on main with a repair
record. A later successful revision can pass independently. Never infer a
theorem from a green build. See [verified](https://github.com/AnarchoSystems/Collatz/tree/verified)
for the last recorded passing snapshot. Verify the SHA before relying on
a badge. The ledger's verify section gives exact run IDs and the
[badges reports](https://github.com/AnarchoSystems/Collatz/tree/badges/reports)
give the comparator summary by commit, run and attempt.

Certification needs both exact main runs and a strict successful report.
The check covers pinned Std and optional Mathlib builds, audits, sampled
A5 and regression tests, exported declarations and dependencies,
independent kernel replay, reference equivalence and preservation of the
conjecture. Only standard axioms are permitted. ProofTarget may be absent.
Only the separate proof field verified establishes the checked proof
target. The comparison cannot certify prose, source fidelity of arbitrary
malicious exports, omitted private declarations, or every interpretation
of a result. The verified branch advances by fast-forward only. Its initial
snapshot cfb86db passed CI run 49434619026 and verification 49434619096.

## Owner controls

* Set the Actions variable COLLABORATION_V2 to off, disable Research desk
  and cancel any active desk run for an immediate stop. CI is independent.
  Recheck main and intent before any manual recovery. Never force a ref.
* Staging allows owner workflow dispatch only. Live enables PR and scheduled
  triggers. Values are lowercase. Dispatch tick to advance one phase,
  reconcile for a full scan, daily for maintenance or probe for a benign
  two-model diagnostic. Use a fresh dispatch instead of a GitHub rerun.
  Retry with a PR number clears a hold for **fresh** checks. It cannot
  override a malicious disposition or grant a SAFE vote.
* Inspect credentials and service status on repeated failures. Restore
  CLAUDE_CODE_OAUTH_TOKEN via GitHub Secrets if its subscription expires.
  Keep extra paid usage disabled. Do not copy tokens to ledger or logs.
* Initialize is for first setup only. A missing ledger fails closed.
  Restore the last known good ledger commit from Git history, reconciling
  main ancestry and dispositions before resuming. Do not initialize over
  lost history. If a submission is too large, unavailable or outside the
  boundary, preserve the PR and have the owner assess a bounded resubmission
  with attribution. Never mark unchecked text safe.
* Check new deployments with `python3 -I -m unittest discover -s scripts/gate`
  and `git diff --check`. The archive under legacy is historical data.
  Do not enable a previous writer alongside the desk.

## Credit and contributor comments

Fork, research and submit a PR. No coordination, issue assignment,
negotiation, rebase or further action is normally necessary. A closed
submission may have been consolidated, reorganized, partly incorporated
or declined. GitHub keeps the original PR. The comment links the
canonical publication and explains scope, omissions and reasons.

The desk resolves non-merge commit authors by exact Git object ID through
GitHub. It preserves safe author names and recognized GitHub noreply
addresses, otherwise using the linked account's ID-based noreply address.
If GitHub links no author the PR account gets credit. The lowest accepted
PR number supplies the first author, newest contributing commit first.
Other distinct linked authors receive Git co-author trailers. Automation
commits the result. Maintenance carries no researcher byline. This is
commit-level credit, without inference about who wrote an individual line.

Ledger items double as a notification outbox. The desk checks all comment
pages for its own revision marker before posting and updates the same
receipt after recovery or verification. A failed delivery leaves a retry
record and prevents automatic closure. Holds use fixed wording.
No raw submission or classifier response is quoted. The outcome summary
and omissions pass publication screening and are rendered as inert text.

## What preservation checks

Security, editorial acceptance and asynchronous verification are separate.
Main may advance first. The original PR head and fork, input digest,
changed modules and theorem mappings are fixed in a screened record under
`coordination/proofs/`. Only the desk supplies the envelope. Historical
records are retained and their aggregate digest is checked against the
ledger before certifying current main. Preserve old theorem entry points
and definition layers through refactors.

A separate uncredentialed job rebuilds submitted modules at the exact
head using pinned build definitions. The comparator checks the original
theorem types and the transitive kernel definitions they mention, including
instances. Binder names may change. Full integrations also cover unmapped
public module theorems by identical name, excluding generated equation
lemmas. Partial formalizations cover only explicitly accepted mappings.
A stronger replacement needs an old-statement wrapper whose proof directly
applies the canonical theorem. More elaborate conversions may require
intermediate lemmas or preservation of the old API. A changed predicate
under the same name fails even if the surface theorem looks unchanged.

Nanoda replays both exports. Con-Ron independently replays the protected
reference targets. Missing originals, incompatible definitions, unsupported
bridges, proof holes in mapped results and nonstandard axioms fail closed.
Failures enter the regular repair path. See the immutable report's
`preserved` count. Paper arguments, rejected claims, unfinished portions,
private helpers and definitions outside the checked statements receive
no independent preservation claim. These checks do not prove editorial
completeness or that an original hypothesis is satisfiable. Historical
rebuilds cost time proportional to the retained submissions. Unavailable
Git objects or incompatible future toolchains require owner recovery.

## Staged packages

The ledger retains the pinned revision, fork, input hash, deterministic
unit hashes and votes, a dependency-ordered plan and a results prefix.
Each file or commit group is screened separately (40 files or 200 commits,
120,000 bytes), then both classifiers assess the entire package together
(up to 80 files, 400 commits and 240,000 bytes). No partial clearance.
Opus inventories up to 24 coherent results. A separate panel checks the
plan before use. Each stage can make 20 edits and map 100 claims, subject
to the existing publication size limit. Earlier result numbers identify
dependencies. Adapt to the current tree and check prior partial or rejected
dependencies before using them. The daily curator extracts common foundations
by subject into Collatz/Shared/. Keep prior APIs and preservation obligations.

Each stage updates the same revision receipt. The screened publication and
ancestry checkpoint precede the next result. Only the final disposition
permits closure. New revisions repeat admission and retain historical records.
Stage checks cover explicitly mapped claims. A fully accepted package ending
in a formal stage additionally checks the combined inventory. Paper results
are never certified. Inspect holds and model retries in the ledger. Resource
limits apply across all stages and daily budgets can defer work.

## Independent panels and recovery

The planning job alone holds the writer lock. It reserves one phase per PR,
uploads separate hashed requests and launches isolated reusable workflows.
Each panel wakes the desk once. The next planner reads completed artifacts by
reserved run, slot and model while slower siblings continue. The regular
schedule recovers missed wakes. Missing results expire after 35 minutes
or earlier on completed runs. Never rerun a panel to recover it. Use a new tick.

The desk prefetches up to 16 independent Git snapshots. Security panels
and Opus each start at four slots and grow to eight with successful work.
Publication screening has four slots. Missing responses halve capacity in
the affected pool and trigger exponential cooldown. This is a conservative
proxy for provider pressure. Configure ceilings in desk.py within the 20
request slots in collaboration.yml. Provider and GitHub limits still apply.

Inspect workers, capacity, proposals, parked, retries and intent in the ledger.
Compatible proposals share a publication. Changed parents require rebuilding
and fresh screening. Conflicting edits return to the editor. Only the writer
can update main. Completed package results retain their original obligations
on policy migration.

For automated publications the desk tracks building and replaces next_build
with the latest tip during a build. After completion or a two-hour recovery
timeout it checks the newest tip. Direct pushes may trigger CI separately.
A cumulative receipt records covered_by only after certified preservation
and an ancestry check. Historical proof manifests remain mandatory.
