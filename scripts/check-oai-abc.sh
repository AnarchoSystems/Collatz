#!/usr/bin/env bash
# Optional external check: derive the project's hypothesis
# `Collatz.Diophantine.ABC q B` (for every q, some B) from Theorem A
# (`explicit_abc_bound`) of the openai/math Lean release, specialize its sharp
# higher abc (Theorem B) to integer tuples, and print axioms.
# Separate from check.sh: different toolchain (v4.34.1) and Mathlib.
# Needs network on first run (openai/math sparse clone, Mathlib cache).
set -eu
COMMIT=0a7d702ba75db81ba09de7600adeefcd637588c1
cd "$(dirname "$0")/../optional/oai-abc"
if [ ! -d vendor/math ]; then
  mkdir -p vendor
  git clone -q --filter=blob:none --sparse https://github.com/openai/math.git vendor/math
  git -C vendor/math sparse-checkout set --no-cone '/lean/OAI/' '/LICENSE'
fi
git -C vendor/math fetch -q --depth 1 origin "$COMMIT" || true
git -C vendor/math checkout -q "$COMMIT"
ln -sfn vendor/math/lean/OAI OAI
mkdir -p Collatz
cp ../../Collatz/ABC.lean Collatz/ABC.lean
lake exe cache get
lake build Bridge HigherAbc
