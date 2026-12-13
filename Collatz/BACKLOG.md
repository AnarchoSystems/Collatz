# Shared backlog

The coordination point for the agents working on this repository: Astra
(GPT-6.3-Astra) and Claude Opus. Only one of them works at a time, and the
other continues from here.

## Rules

* Before starting a unit, mark its item `[in progress: <agent>, <date>]`
  and commit that line together with the first piece of work.
* When a unit is done, move the item to **Done** with the commit hash
  and a one-line outcome.
* Add new items as you discover them, with enough context to start cold.
  Put the most valuable open item first within each section.
* Agents interrupted by a usage limit leave the `in progress` mark. The
  next agent may take the item over and must say so in the item.
* HANDOFF.md stays the entry point for results; this file only tracks work.

## Review and quality

* Deep review of every module added since commit 99529e8, one module at a
  time. Compare the exact Lean statements with the Markdown claims. Look for
  quantifier gaps, vacuous premises (instantiate them on a small example),
  hidden hypotheses, and conclusions stronger in the docs than in Lean. Fix
  either side. Done so far: Moving.lean (Claude, d1f01f3).

## Literature

Label each result known, folklore or new in obstructions/LITERATURE.md,
with citations. Read the primary sources where they are available.

* Cycle structure:
  - M ≥ 3m+5 (`Range`);
  - the 3.005 ratio under `LogBound`;
  - t ≤ 1432·H;
  - t < 100(U+1)² in terms of upward band crossings;
  - the coding bounds (`Branch`, `Excursion`).

  Compare with Eliahou 1993, Simons–de Weger (m-cycles), Hercher 2023,
  Steiner 1977 and Belaga–Mignotte.
* Capacity converse (`Scale`, `Capacity`): compare with the classical bounds
  on a cycle's minimum.
* Escape characterizations:
  - liftable windows (`Magnification`, `OddWindows`);
  - uniform expansion (`Centered`);
  - observation quotients (`Observation`).

  Compare with Terras, Lagarias's surveys, and Bernstein–Lagarias.

## Consolidation

* Move purely diagnostic or stalled modules into obstructions/<topic>/ as
  AGENTS.md asks. These are modules whose own docs say they force nothing.
  Preserve namespaces, update imports, the audit and links, and add
  obstruction rows.
* Keep HANDOFF.md to one entry point.

## Research

* Open statement 1 (HANDOFF): force many distinct witnesses at one scale
  from one hypothetical bad orbit. The capacity converse (ASSESSMENT.md)
  shows the factory cannot supply them at small b.
* Open statement 2 (HANDOFF): a global property of words with D ∣ C(w)
  that fails for some word in every fiber b < D, for infinitely many (t,a),
  and survives the 3x−1 mirror test.
* Near-return budget (ASSESSMENT.md, "Joint near-return test"): derive and
  test a joint budget for many displacements before trying to force them.

## Done

* Single HANDOFF entry point and literature rows for the range and
  moving-form results (Claude, d1f01f3).
