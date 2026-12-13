#!/bin/bash
# This smoke test has no path for a PR checkout, secrets or bind mounts.
set -euo pipefail
image=$(docker image inspect collatz-dev:4.36.0 --format '{{.Id}}')
id=$(docker create -i --network none --read-only --tmpfs /tmp:rw,noexec,nosuid,nodev,size=96m \
    --user 1000:1000 --cap-drop ALL --security-opt no-new-privileges \
    --pids-limit 64 --memory 1g --memory-swap 1g --cpus 1 --ulimit fsize=8388608 \
    --log-driver none "$image" bash -eu)
trap 'docker rm -f "$id" >/dev/null' EXIT
test "$(docker inspect -f '{{len .HostConfig.Binds}}' "$id")" = 0
timeout 45 docker start -ai "$id" <<'PROBE'
test "$(id -u)" = 1000
test "$(ls /sys/class/net)" = lo
test ! -S /var/run/docker.sock
test -z "${SSH_AUTH_SOCK:-}"
grep -E '^CapEff:[[:space:]]+0+$' /proc/self/status
grep -E '^NoNewPrivs:[[:space:]]+1$' /proc/self/status
grep -E '^Seccomp:[[:space:]]+2$' /proc/self/status
if touch /home/ubuntu/probe 2>/dev/null; then exit 1; fi
cd /tmp
echo 'example : True := by trivial' > Test.lean
lean Test.lean
echo '#eval IO.FS.writeFile "/home/ubuntu/probe" "test"' > Test.lean
if lean Test.lean >probe.log 2>&1; then exit 1; fi
grep -F "read-only file system" probe.log
test ! -e /home/ubuntu/probe
PROBE
test "$(docker inspect -f '{{.State.ExitCode}}' "$id")" = 0
