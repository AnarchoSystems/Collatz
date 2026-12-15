import Lean
/-!
Lists the constants defined in the project's modules, one per line, for
`leanexport`. Trusted tooling (protected path); run in the untrusted build job:

    lake env lean --run scripts/gate/ListDecls.lean <root modules...>

Only names that survive a `toString`/`toName` round trip are listed (private
and macro-scoped names cannot be passed on a command line); they still enter
the export as dependencies of the listed constants.
-/
open Lean

def projectPrefixes : List Name := [`Collatz, `obstructions, `Sieve, `ProofTarget]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let direct := args.head? == some "--claims"
  let args := if direct then args.drop 1 else args
  let mods := args.toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules mods {} (trustLevel := 0)
  let mut out := #[]
  for (name, ci) in env.constants.map₁.toList do
    -- Compiler-only auxiliaries (`_unsafe_rec`) and unsafe/partial code have no
    -- kernel meaning; external checkers reject them, and no theorem uses them.
    if ci.isUnsafe || ci.isPartial then continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless projectPrefixes.any (·.isPrefixOf mod) do continue
    if direct && (!args.contains mod.toString || !ci.isTheorem || name.isInternal) then continue
    if name.toString.toName == name then out := out.push name.toString
  for n in out.qsort (· < ·) do IO.println n
