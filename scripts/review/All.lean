import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  for (name, decl) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless #[`Collatz, `obstructions, `Sieve].any (·.isPrefixOf mod) do continue
    if let .axiomInfo _ := decl then throwError "project axiom {name}"
    unless decl.isTheorem do continue
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {name}"
    count := count + 1
  if count == 0 then throwError "empty audit"
  IO.println s!"ALL_CHECKED {count}"
