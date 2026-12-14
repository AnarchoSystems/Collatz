import Mathlib
/- Parse candidate source as data. Never import or elaborate its modules. -/
open Lean

run_cmd do
  let some root ← IO.getEnv "INVENTORY_DIR" | throwError "missing inventory directory"
  let mut names : Array String := #[]
  for entry in ← System.FilePath.readDir root do
    let tree ← Parser.testParseFile (← getEnv) entry.path
    let mut scopes : List Name := [.anonymous]
    let mut count := 0
    for cmd in tree[1].getArgs do
      let kind := cmd.getKind
      if kind == `Lean.Parser.Command.namespace then
        scopes := (scopes.head! ++ cmd[1].getId) :: scopes
      else if kind == `Lean.Parser.Command.section then
        scopes := scopes.head! :: scopes
      else if kind == `Lean.Parser.Command.end then
        if scopes.length < 2 then throwError "unexpected end"
        scopes := scopes.tail!
      else if kind == `Lean.Parser.Command.declaration then
        let decl := cmd[1]
        unless [`Lean.Parser.Command.theorem, `Lean.Parser.Command.definition,
                `Lean.Parser.Command.abbrev, `Lean.Parser.Command.opaque].contains decl.getKind do
          throwError "unsupported declaration {decl.getKind}"
        let id := decl[1][0].getId
        if id.isAnonymous then throwError "unnamed declaration"
        let name := scopes.head! ++ id
        if cmd[0][4][0].getKind == `Lean.Parser.Command.meta || !cmd[0][5].isNone || !cmd[0][6].isNone then
          throwError "unsupported declaration modifier"
        let name := if cmd[0][2][0].getKind == `Lean.Parser.Command.private then
          mkPrivateNameCore entry.fileName.toName name else name
        names := names.push name.toString
        count := count + 1
      else unless [`Lean.Parser.Command.open, `Lean.Parser.Command.variable,
                   `Lean.Parser.Command.universe, `Lean.Parser.Command.eoi,
                   `Lean.Parser.Command.noncomputableSection, `Lean.Parser.Command.moduleDoc].contains kind do
        throwError "unsupported command {kind}"
    if count == 0 then throwError "no named declarations in {entry.fileName}"
  let some output ← IO.getEnv "INVENTORY_OUT" | throwError "missing output file"
  IO.FS.writeFile output (toJson names).compress
