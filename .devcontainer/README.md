# Lean development on Linux amd64

Build from the repository root with Docker.
Allocate at least 12 GiB to Docker for the Std build. The generated ancestor tables are memory intensive.

    docker build -t collatz-dev:4.36.0 .devcontainer
    docker run -it --init --name lean-work --memory=12g --cpus=4 -e LEAN_NUM_THREADS=3 --cap-drop ALL --security-opt no-new-privileges collatz-dev:4.36.0 bash
    git clone https://github.com/AnarchoSystems/Collatz.git work
    cd work
    git rev-parse HEAD
    test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
    set -eo pipefail
    bash check.sh | tee /tmp/std.log
    python3 scripts/check_axiom_output.py /tmp/std.log
    python3 scripts/a5check.py
    python3 scripts/test_lease.py
    python3 scripts/lease.py validate

Resume with `docker start -ai lean-work`. The checkout lives inside the
container. Record the commit and use `git checkout --detach SHA` after
cloning to reproduce a given revision. Ubuntu's base digest and the Lean
release checksum are pinned. Apt packages receive distribution updates.
The image uses the pinned toolchain directly and does not switch versions.

For the optional Mathlib check, in the same shell from the repository root:

    lake --dir optional/sieve exe cache get
    bash scripts/check-sieve.sh | tee /tmp/sieve.log
    python3 scripts/check_axiom_output.py /tmp/sieve.log
    lake --dir optional/sieve env lean optional/sieve/Sieve/ReferenceCollatz.lean | tee /tmp/ref.log
    python3 scripts/check_axiom_output.py /tmp/ref.log

The Dev Containers configuration clones main into a fresh anonymous
volume on creation. Push or export changes before rebuilding. This is a
development setup for trusted code. Editor integrations may forward
credentials. Do not use this setup to run untrusted submissions.
