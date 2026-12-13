#!/usr/bin/env bash
# Optional Mathlib check: proves Combined.Sieve and the unconditional A5.
# Separate from check.sh, which builds with Std only.
set -eu
cd "$(dirname "$0")/../optional/sieve"
lake build
lake env lean Audit.lean
