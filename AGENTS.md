# Maintaining the Collatz research tree

Read README.md and obstructions/README.md before choosing a direction.
Use the index to locate relevant results before reading long proofs.

* Keep the current hypothesis, reusable definitions, general lemmas and
  adversarial maps in Collatz/. Update the root README with the active
  question and a link to the current work.
* When an approach stalls, move its specialized modules and notes into
  obstructions/<topic>/. Give each obstruction a descriptive directory.
  Use common/ or misc/ under obstructions only when no topic fits.
  Add a short row in obstructions/README.md with the attempted inference,
  the result, the exact failure or missing estimate and a link to details.
  Preserve useful intermediate results and distinguish conjectural inputs,
  informal deductions, computational evidence and checked Lean statements.
* Keep reusable modules independent of the archive. Preserve declaration
  namespaces on moves. Update module imports, scripts, Lake targets and
  Markdown links. Run commands from the repository root.
* Before accepting a reduction, test it on the mirror and other relevant
  maps. Record the step that distinguishes them. Explain separately what
  is proved for cycles and for escape.
* Use the pinned Lean toolchain and Std for the default build. Keep open
  inputs explicit as hypotheses. Add important results to scripts/Audit.lean.
  Run bash check.sh and git diff --check before committing verified
  milestones separately. Keep optional Mathlib checks separate.
