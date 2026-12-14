# Security of the contribution pipeline

This file describes what the automatic pipeline guarantees, which parts are
trusted, and what is not enforced. The owner (the holder of the
`AnarchoSystems` account) owns it.

## Threat model

The attacker can:
* open issues, comments and pull requests from any account or fork;
* control every byte of a contribution: Lean, Markdown, filenames, modes,
  commit messages, PR text, and the build's output and logs;
* prompt-inject the manager model, so that it returns any verdict and any
  text.

The pipeline must still prevent the following, even if the manager's
judgement is arbitrarily bad:
* credential theft;
* privileged execution of contributor code;
* changes to processes (governance);
* forged verification results or badges;
* changes to the verification infrastructure.

Out of scope:
* a compromised owner account;
* compromised GitHub, Lean or Mathlib infrastructure (see the TCB below);
* the content quality of merges inside the allowed boundary. That depends
  on the model review, and any merge can be reverted.

## Pipeline

| stage | runs | credentials | contributor code |
|---|---|---|---|
| `lean compiles` (ci.yml) | main or manual dispatch | read-only token | yes. Status only, never used for merging |
| verify / policy | main | read token | no. Reads Git objects as data in a bare repository |
| verify / inventory | main | none | only restricted syntax, against base dependencies |
| verify and review / wake | main | dispatch only | no checkout, model or artifacts |
| verify / build | main's scripts | **none** (`permissions: {}`, anonymous fetch, no caches) | yes. Builds and exports kernel terms |
| verify / check | main | none | no. Kernel replay and comparator over the export |
| verify / report | main | statuses, issues, contents (badges) | no Lean. Consumes only the trusted jobs' outputs |
| manager scheduler (manager-pr.yml) | main | dispatch, update-branch, statuses, merge | no; no model |
| manager review (manager-review.yml) | main | model: read-only token, **no tools** | no |
| manager review / record | main | statuses, comments | no. Validates the model's output |
| manager issues | main | model: no tools; record job: issues | no |

Only job outputs cross from a trusted job to a later one. Artifacts are
treated as untrusted: the build's export, and prompts that contain
contributor data.

## What blocks an automatic merge

`scripts/gate/manager.py authorize` re-reads all of the following right
before the merge, in a serialized job:
* The PR is open, not a draft, and targets main.
* Its head equals the planned head. The merge call passes `sha=`, so
  GitHub refuses it if the head moved in between.
* It has none of the labels `hold`, `needs-owner`, `process-change`,
  `changes-requested` or `needs-astra`.
* It links (`Closes #n`) only open issues that are labelled `ready` and
  not on hold. This is re-read, so revoking `ready` stops the merge.
* The head contains the current main. Verified tree = merged tree, because
  a squash of an up-to-date branch has exactly the head's tree.
* The newest `gate` status on the head:
  * was created by `github-actions[bot]`;
  * says `ok patch=P base=M`, where M is the current main;
  * links to a run of `.github/workflows/verify.yml` that was dispatched
    on main at commit M and concluded with success;
  * comes from a run whose title is `verify pr=N head=H base=M`.

  This verifies the provenance of the verification.
* There is a `manager-review` status `approve patch=R` from a completed,
  successful `manager-review.yml` run on main.
  * The run title must match the PR and reviewed commit exactly. P hashes
    the raw Git diff with full blob IDs, paths and modes. R binds P to
    the PR number, title and body. Both use 160 bits of SHA-256. When main moves and the branch is updated without
    changing the contribution, the verdict carries over and no new model
    review is needed.
  * The scheduler looks up the original run on a prior PR commit. It never
    copies approval to another commit.
* Only allowlisted research paths qualify. The manager rechecks the
  comparison and strict GitHub Actions gate rule. The gate must be issued
  by the verification workflow on the exact current main commit.
* Fewer than 5,000 PRs merged into main in the last 24 hours, with fewer
  than 100 from the current author. Direct pushes and unmerged PRs are excluded.
* Eligible Lean and Markdown merges run by default. Set `MANAGER_AUTOMERGE=false`
  to pause. Paused PRs get `manager-approved` after approval.

### `gate` = policy + build + kernel + comparator

1. **Policy** (`policy.py`, Git objects only). Every changed path must be
   on an allowlist:
   * `Collatz/**.{lean,md}`
   * `obstructions/**.{lean,md}`
   * `optional/sieve/Sieve.lean` and `optional/sieve/Sieve/**.lean`
   * `FACTS.md`
   * the two `Audit.lean` files

   These are excluded from the allowlist: `ReferenceCollatz.lean`,
   `AGENTS.md`, `CLAUDE.md`, `STRATEGY.md`, lakefiles, manifests and
   toolchain files.

   Anything else escalates to the owner (`needs-owner`, plus
   `process-change` if paths outside the boundary changed). So do the
   following:
   * modes other than `100644`, which covers symlinks, submodules and
     executables;
   * unusual or hidden path names and case collisions;
   * invisible or bidirectional characters;
   * text that reads like instructions to an agent, in added lines,
     commit messages, or the PR title or body.

   Binary or non-UTF-8 files, size limits (1 MB per file, 5 MB total, 200
   files, 200 commits) and Sieve modules not imported by `Sieve.lean`
   lead to rejection. Lean sources go through `leansrc.py`, a lexer that
   handles comments, strings and quoted identifiers. It rejects:
   * `axiom`, `sorry`, `admit`, `prelude`, `unsafe`, `native_decide` and
     `ofReduceBool`;
   * `initialize`, `run_cmd` and other `#` commands except a few
     inspection commands;
   * macros, syntax, notation and elaborators;
   * `Lean.Elab`, `Lean.Meta` and other meta imports, `IO`, `System.`;
   * `debug.` options;
   * attributes outside an allowlist (`implemented_by`, `extern`,
     `csimp`, `norm_num` extensions and so on).

   The separate inventory job reads exactly one changed research module
   from pinned Git blobs, plus narrowly append-only import and audit indexes.
   It parses imports first and builds only validated dependencies on main.
   The source stays outside the module path. For each command it recursively
   checks syntax nodes against `syntax.txt`, then elaborates that same syntax
   tree synchronously. It replays every new constant against the original
   kernel environment using Lean's replay API. Unsafe, partial and axiom
   declarations fail, including generated ones. Lean checks the transitive
   axioms of every local constant. The separate export must also contain
   every explicitly named declaration, including private helpers.
2. **Build** (untrusted, disposable, credential-free). It builds the
   candidate with a toolchain pinned by SHA-256 (no elan, no caches). It
   lists the project's declarations with `ListDecls.lean` and exports
   them, with all dependencies including Mathlib and core, with
   `leanexport`.
3. **Check** (trusted, runs no contributor code).
   * nanoda (an external kernel) replays the whole export.
   * con-ron (`--verified`) replays the closure of the targets.
   * `comparator.py` parses the export strictly and fails closed. It
     computes, for every declaration, the transitive set of axioms used
     by its type, value or proof, so a contributor's audit output is never
     trusted. It also fingerprints the closures of:
     * `ReferenceCollatz.Statement`;
     * the standard axioms;
     * `Iff`;
     * `Collatz.Conjecture`.

     It compares these with `scripts/gate/reference.json` from main.
   * It checks that `ReferenceCollatz.equivalent : Collatz.Conjecture ↔
     Statement` and that `verifiedCollatz : Statement`.

   So the following are all detected, without trusting the elaborator, the
   exporter or the contributor's logs:
   * a redefined `Nat`, instance, `iterate` or axiom;
   * a weakened statement;
   * an ill-typed proof;
   * a hidden `sorry`.
4. **Gate success** needs all of these:
   * the policy passes;
   * the build succeeds;
   * both kernels accept;
   * the comparator reports no errors;
   * the statement matches;
   * only `propext`, `Classical.choice` and `Quot.sound` are used.

   A change to the closure of `Collatz.Conjecture` escalates to the owner
   even when its equivalence proof still checks.

### Badges

`verify.yml` on main computes the badges. Its `report` job holds
`contents: write` and runs no Lean. It draws from the values validated by
the trusted `check` job, and only if main has not moved.
* **statement matches Mathlib**: the fingerprint matches and
  `equivalent` is kernel-checked with standard axioms.
* **Collatz proven**: `verifiedCollatz` is kernel-checked with standard
  axioms and has the reference type.
* **standard axioms used**: computed transitively over every exported
  declaration. `sorry` makes it orange. Any other axiom makes it red and
  fails the run.
* **lean compiles**: the CI badge. It reports status, not authorization.

## The model

The manager model gets all inputs inline in its prompt:
* untrusted data inside randomly tagged blocks;
* untrusted excerpts from main, including previously merged research.

It has no tools: no shell, no file access, no web and no GitHub MCP. It
returns one JSON object. The record job validates it strictly:
* the schema;
* PR number, patch-id and a per-invocation nonce, so the verdict is bound
  to this invocation;
* `injection_suspected` forces escalation.

Model text is sanitized before posting:
* HTML comments and marker words are removed;
* mentions are defused;
* token-like strings are redacted;
* hidden characters are removed;
* the length is capped.

Issue triage may only add labels from a fixed list. It cannot grant
`ready` on an issue marked `process-change`, `needs-owner` or `hold`, or
on a pull request.

Regex checks for injection (`injection.py`) are early warnings that route
to the owner. They are not a defence. The defence is that nothing the
model says can widen what the deterministic checks allow.

## Resource limits

Daily limits use a rolling 24-hour window. A full window pauses the
affected operation until capacity becomes available.

| Operation | Repository total | Individual limit |
|---|---:|---|
| Verification dispatches | 300 | 8 per PR excluding cancellations and successes on superseded bases |
| PR model reviews | Provider budget | One review runs at a time. No daily review count. |
| Merged PRs into main | 5,000 | 100 per PR author, including owner merges |
| Issue triage and `@claude` | Provider budget | 10 requests per author, rising to 100 after a merged PR into main |

The author limit counts attempts, including pending and failed model calls.
Automatic issue retries do not consume additional author slots. GitHub's
actor-filtered history is checked before invoking the model. Incomplete
history blocks new requests. A search result for contributor credit must
be confirmed by the PR's live author, merge timestamp and base branch.
Credit never affects merge checks. These are ceilings. Actions capacity,
API quotas, strict updates to main and verification limits can bind earlier.

### Retrying model failures

If a model job fails, times out or returns no valid structured response,
the recording job schedules a retry. The scheduler looks for eligible work
after 30 minutes, then 1, 2, 4, 8, 16, 32, 64 and 128 hours, then every
seven days. Scheduled runs can start late. Cancellation, failed preparation
and GitHub outages can prevent recording a retry. No provider error string
or model-generated time is trusted.

A bot status on the reviewed head binds the delay to the review key.
A different revision can be reviewed immediately. A valid verdict ends
the attempt, including a request for changes. A delayed PR does not block
another review. Issue retries use the `triage-retry` label and one editable
bot note with the original event type, attempt number and GitHub update time.
Each retry reads the current thread. A successful response clears the label.
Closed, locked or held issues do not retry. The inactivity job exempts
pending retries. Neither retry metadata nor contributor credit grants approval.

Other limits apply independently.

* branch updates: 3 per head;
* diffs over 45,000 bytes go to the owner instead of the model;
* job timeouts on every job.

## Trusted computing base

* GitHub: Actions, the permission model, statuses, rulesets, the merge
  API. Also the secrecy of the default token and of
  `CLAUDE_CODE_OAUTH_TOKEN`.
* Main's workflows and `scripts/gate/*`, `scripts/badge.py`, and the
  pinned Action SHAs:
  * `actions/checkout`
  * `actions/upload-artifact`
  * `actions/download-artifact`
  * `anthropics/claude-code-action`
* The Lean v4.36.0 release tarball (SHA-256 pinned). From it we use:
  * nanoda and con-ron, the kernels;
  * the tar and zstd decoders on the runner;
  * Python's standard library.

  Source replay trusts the pinned parser, elaborator, allowed tactics,
  kernel, Lake, base dependencies and Mathlib cache. The separate export
  is checked by external kernels and the comparator.
* `scripts/gate/reference.json`: it defines what "the statement" means.
  Regenerate it only by owner decision, with `comparator.py
  --write-reference` on a trusted export.

## Limitations and unenforceable assumptions

* **Source and export.** Source replay establishes the changed module's
  kernel validity independently of the untrusted build. It does not prove
  byte-for-byte identity of proof terms across elaborations. The axiom
  badge covers the checked export. Changes spanning several Lean modules,
  unsupported syntax and some compiler-generated auxiliaries require
  splitting the change or owner intervention.
* **Elaboration.** Both builds use separate disposable runners without
  repository permissions. The syntax allowlist limits which trusted
  elaborators can execute. A bug in an allowed tactic, parser, dependency
  or kernel remains a risk. No job executing Lean can merge or publish.
* **The model can approve bad but well-formed mathematics or prose**
  inside the allowed paths. Mitigations:
  * the review is fixed to the reviewed patch;
  * merges are capped;
  * merges can be reverted;
  * the owner can set `hold`.
* **Up-to-date check.** The merge API re-checks the head (`sha=`). For
  main, our serialized job checks it; owner merges do not take part in
  that serialization. The ruleset's "require branches to be up to date"
  closes this gap. Without it, an owner merge between our check and our
  merge could land a tree that was not verified as merged.
* **Mutable metadata.** GitHub does not atomically lock labels, issue
  state or PR text with the merge. A veto arriving after the final read
  can race the merge. Keep automatic merging disabled if this matters.
* **Write access.** Statuses and runs from any workflow in this
  repository are as trusted as `github-actions[bot]`. Anyone with write
  access can push a branch with a workflow that posts statuses.
  Contributors, including Astra, must therefore not have write access;
  they work from forks.
* **The Claude action** itself (`anthropics/claude-code-action`) is
  trusted to honour `--tools ""` and `--disallowedTools`. Not
  verified here: whether a given version injects extra tools.
* **Model output** is trusted for nothing except an enum, a bound nonce,
  and text that is sanitized before posting.
* **Lean pinning.** Mathlib is pinned by `lake-manifest.json` (protected),
  and its cache is fetched only in the untrusted job.

## Owner settings

* Secret `CLAUDE_CODE_OAUTH_TOKEN`, for the review and issue jobs.
* Set `MANAGER_AUTOMERGE=false` to pause automatic merges.
* Ruleset on main:
  * required status checks: `gate` only, from GitHub Actions. Remove
    "Std build and audit": branch updates made by the workflow token do
    not trigger CI, so a required CI check would block every updated PR.
  * enable "Require branches to be up to date before merging";
  * keep the PR requirement and the owner-only bypass;
  * keep force pushes and deletion blocked.
* Actions settings:
  * default workflow permissions read-only;
  * Actions may not approve PRs;
  * keep fork workflow approval enabled. The ordinary PR route does not
    need to run the contributor's copy of CI;
  * optionally, allow only the pinned actions.
* No write access for anyone but the owner. Astra and the harness should
  use a machine account without write access, working from a fork.

## Inactive issues

An hourly job uses read-only repository and PR access plus issue write
access. It warns after 24 hours without updates and closes as not planned
after another 24 hours of inactivity. It requires the latest comment to
be its own bot warning and rechecks the issue and open PR claims before
writing. GitHub does not offer a single transaction across these reads
and the issue update. A concurrent comment may require reopening.
Manual runs are dry runs. Each run takes at most ten actions and scans
at most 500 entries. Incomplete comment or claim lists prevent closure.
Scheduled runs may be delayed. See CONTRIBUTING.md for exemptions.


## One-shot recovery (owner decision, 2026-12-14)

The serialized recovery workflow on main scans open eligible PRs oldest
first, including old submissions. Only a confirmed conflict, substantive
gate failure or authenticated change request qualifies. Cancelled and
incomplete jobs do not consume the repair. The model has no tools and
returns nonce-bound literal substitutions. A different job constructs
regular blobs only at existing contribution paths. No proposed code is
checked out or executed. The protected merge path is unchanged.

The reserved upstream branch recovery/pr-N binds a published attempt to
its original PR. Publication resumes from that ref after an API outage.
The original closes only after the replacement exists or a terminal
decision. A failing replacement closes without recursion. The replacement
needs a fresh gate and independent review. Holds and owner-only cases
remain manual. MANAGER_RECOVERY=false pauses new recovery runs.

If repository policy forbids Actions from opening PRs, leave approvals
disabled and create the PR from the reserved branch as owner, retaining
the original issue links. The next scan recognizes it.
