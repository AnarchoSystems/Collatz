import Lean
import Lean.Replay

/- Trusted front end for the automatic research subset. The input file is
   never placed on LEAN_PATH. Only load dependencies built from the base.
   Check the very syntax object we elaborate, before each command. -/
open Lean Lean.Elab Lean.Elab.Frontend

partial def checkSyntax (allowed : Std.HashSet String) (s : Syntax) : IO Unit := do
  match s with
  | .missing => throw (IO.userError "incomplete syntax")
  | .node _ k args =>
    unless k == `null || allowed.contains k.toString do
      throw (IO.userError s!"unsupported syntax {k}")
    for arg in args do checkSyntax allowed arg
  | _ => pure ()

def checkErrors (msgs : MessageLog) : IO Unit := do
  if msgs.hasErrors then
    for m in msgs.toList do
      if m.severity == .error then IO.eprintln (← m.toString)
    throw (IO.userError "source replay failed")

partial def checkedCommands (allowed : Std.HashSet String) : FrontendM (Array Name) := do
  let mut names := #[]
  repeat
    updateCmdPos
    let st ← getCommandState
    let sc := st.scopes.head!
    let ctx := { env := st.env, options := sc.opts, currNamespace := sc.currNamespace,
                 openDecls := sc.openDecls : Parser.ParserModuleContext }
    let (cmd, ps, msgs) := Parser.parseCommand (← getInputContext) ctx (← getParserState) st.messages
    checkErrors msgs
    IO.eprintln s!"checking {cmd.getKind}"
    checkSyntax allowed cmd
    if cmd.getKind == `Lean.Parser.Command.eoi then break
    if cmd.getKind == `Lean.Parser.Command.declaration then
      let d := cmd[1]
      unless [`Lean.Parser.Command.theorem, `Lean.Parser.Command.definition,
              `Lean.Parser.Command.abbrev].contains d.getKind do
        throw (IO.userError "unsupported declaration")
      let id := d[1][0].getId
      if id.isAnonymous then throw (IO.userError "unnamed declaration")
      let n := sc.currNamespace ++ id
      names := names.push (if cmd[0][2][0].getKind == `Lean.Parser.Command.private then
        mkPrivateNameCore st.env.mainModule n else n)
    else unless [`Lean.Parser.Command.namespace, `Lean.Parser.Command.section,
                 `Lean.Parser.Command.end, `Lean.Parser.Command.open,
                 `Lean.Parser.Command.variable, `Lean.Parser.Command.moduleDoc].contains cmd.getKind do
      throw (IO.userError "unsupported command")
    setParserState ps
    setMessages msgs
    elabCommandAtFrontend cmd
    checkErrors (← getCommandState).messages
  return names

unsafe def main (args : List String) : IO Unit := do
  let [file, mod, syntaxFile, output] := args | throw (IO.userError "expected file module syntax output")
  initSearchPath (← findSysroot)
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, msgs) ← Parser.parseHeader inputCtx
  checkErrors msgs
  let imports := (HeaderSyntax.imports header).map (·.module.toString)
  if output == "-" then
    IO.println (toJson imports).compress
    return
  let opts := Elab.async.set {} false
  enableInitializersExecution
  IO.eprintln "loading base"
  let (base, msgs) ← processHeader header opts msgs inputCtx (leakEnv := true) (mainModule := mod.toName)
  IO.eprintln "loaded"
  let allowed := Std.HashSet.ofList ((← IO.FS.readFile syntaxFile).splitOn "\n")
  checkErrors msgs
  let (names, state) ← ((checkedCommands allowed).run { inputCtx }).run
    { commandState := Command.mkState base msgs opts, parserState := ps, cmdPos := ps.pos }
  let env := state.commandState.env
  let cs := env.checked.get.constants.foldStage2 (fun acc n c => acc.insert n c)
    (∅ : Std.HashMap Name ConstantInfo)
  if names.isEmpty || names.any (fun n => !cs.contains n) then
    throw (IO.userError "missing source declarations")
  for (n, ci) in cs.toList do
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then throw (IO.userError s!"invalid declaration {n}")
  IO.eprintln "replaying"
  let checked ← base.checked.get.replay cs
  let audit : CoreM Unit := do
    for (n, _) in cs.toList do
      if (checked.find? n).isNone then throwError "missing replayed declaration {n}"
      for ax in ← collectAxioms n do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {n}"
  IO.eprintln "auditing"
  discard <| audit.toIO { fileName := file, fileMap := inputCtx.fileMap } { env }
  IO.FS.writeFile output (toJson (names.map Name.toString)).compress
