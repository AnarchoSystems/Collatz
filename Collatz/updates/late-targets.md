# Coding late visits to a bounded interval

**Lean (PR #167, scheduled result 1), formal-pending.** The module is
[LateTargets.lean](../LateTargets.lean). It uses only `run` and
`run_add` from Core. The PR reports no compile, and nothing has been
verified here.

## Statement

Fix Y and J. A point is an *image point* (`Image Y J a`) if a = run x J
for some x ≤ Y. A *late target* (`Late Y J a`) is a ≤ Y with a = run x t
for some x ≤ Y and t ≥ J. A late target need not be an image point.

A *code* (`Code Y J a p r`) of a consists of the following:

* an image point p;
* r ≤ J;
* a time d with run p d = a;
* run p (d+r) an image point;
* no image point run p i for 0 < i < d+r;
* d = 0 when r = 0.

* `encode`: every late target has a code.
* `unique`: two targets with the same code (p,r) are equal.

## Argument

Follow the orbit from run x J, which is an image point, to a = run x t.
Take p to be the last image point on this stretch, so that a = run p d
with no image point strictly after p up to a. Since a ≤ Y, the point
run a J is itself an image point. So the first image point on the orbit
of a occurs at some r ≤ J.

For uniqueness, if two codes share (p,r) with d < e, then run p (d+r) is
an image point strictly inside the forbidden range of the other code.
The convention r = 0 ⇒ d = 0 handles the case where a is itself an
image point.

Consequence (paper, not formalized here): the map from late targets to
codes is injective, so #Late ≤ (J+1)·#Image.

## Scope

* The lemma uses only determinism of `run`. It therefore holds verbatim
  for the mirror, +5 and any self-map, and separates nothing.
* Cycles and escape: it is a counting device for bounded windows. On its
  own it excludes no cycle or escape. Periodic points in [0,Y] are late
  targets and are counted like any other.
* Related: the deterministic last-return count in
  [odd-climb-bypass](odd-climb-bypass.md) (#159) bounds revisitable
  endpoints by a similar last-point charge.
* Open: confirm the module compiles against Core. Formalize the
  cardinality corollary if it is needed downstream.
