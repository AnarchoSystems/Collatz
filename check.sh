#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
lake build
lake env lean scripts/Audit.lean
