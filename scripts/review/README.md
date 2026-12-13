# Synthetic verification experiments

External intake remains closed. This directory has no live workflow or
merge authority. Do not feed real submissions into it.

Run `python3 scripts/review/test_gate.py` from the repository root.
Run `bash scripts/review/synthetic.sh` after building the development
image. This latter test uses a fresh unprivileged container with a
read-only root, capped scratch space, no network except loopback,
no bind mounts, no credentials and limits on time, CPU, processes,
memory and file size. The host checks the exit code of a fixed probe.
Never trust stdout or the exit status of an arbitrary candidate as a
proof verdict. The kernel is shared. Test this in a dedicated VM before
considering hostile inputs. No secrets or reusable build caches should
be present on a review worker.

## Trusted side

Use an independent clean target checkout with a trusted Git configuration,
no grafts, replace refs, hooks or candidate caches, and the pinned dependencies
already staged. Run `python3 scripts/review/audit.py` there. Missing named
outputs, duplicate results, tool failures and malformed results fail.
Lean also enumerates theorem declarations by originating module for
Collatz, obstructions and Sieve. It follows transitive axiom dependencies
and accepts only propext, Classical.choice and Quot.sound. Explicit premises
stay within theorem types. This covers the default and optional sieve
module trees, excluding other optional projects and standalone scripts.
The existing build, reference equivalence and other CI tests remain necessary.

For synthetic Git objects only, run
`python3 scripts/review/gate.py BASE_SHA TEST_SHA` with full commit IDs.
The caller must supply the authenticated protected target revision
independently of the test commit. The tree comparison accepts exactly
two literal proof replacements for Collatz.Family.at_one. It freezes the
entire statement and all dependencies, including notation, instances,
build scripts and workflows, by source identity. The checker rebuilds
the theorem from trusted literals in its original source context and
audits it. It never checks out the test tree or loads its artifacts.
This is a narrow demonstration. It does not compare arbitrary elaborated
expressions, rebuild downstream modules against the changed proof, or
support new declarations. Intentional changes require a separately
reviewed specification. The gate rejects them by default.

Before any production use, require an independently administered workflow
pinned to a protected target, immutable actions, fresh workers, exact
base and candidate binding and a mandatory status from a trusted issuer.
Invalidate results on either revision changing. Enforce policy for the
workflow, toolchain, trusted specifications, agent instructions, credentials
and lease machinery outside the candidate's control. Keep privileged
reporting separate from disposable execution. Do not use a candidate's
workflow or a successful job name as authorization. No branch protection
or intake settings are modified by these tests.
