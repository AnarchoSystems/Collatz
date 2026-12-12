#!/usr/bin/env bash
# Optional. Run with the project toolchain and a matching Mathlib on LEAN_PATH.
set -eu
cd "$(dirname "$0")/.."
upstream=$(realpath "${1:?Pass the AxiomMath/CollatzPositiveDensity checkout as argument}")
obj=$(mktemp -d)
mkdir -p "$obj/CollatzPosDens"
lake build obstructions.density.Balanced obstructions.density.TopBit
export LEAN_PATH="$PWD/.lake/build/lib/lean:$obj:${LEAN_PATH:?Set LEAN_PATH to a Lean 4.36 Mathlib build}"
for module in Attr Definitions; do
    lean -R "$upstream" -o "$obj/CollatzPosDens/$module.olean" "$upstream/CollatzPosDens/$module.lean"
done
lean scripts/DensityBridge.lean
