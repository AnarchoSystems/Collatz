# Projected returns: the 2-adic cancellation lemmas (PR #190, result 1)

**Formal-pending.** Lean module [ReturnProjection](../ReturnProjection.lean),
namespace `Collatz.ReturnProjection`, Std only. The submission reports a
local build and an axiom check, but neither has been verified here. This
note covers only the arithmetic lemmas. The paper arguments of the same
submission (the additive-energy bound, the progression bound and the
interval count) are recorded separately.

## Setting

Take a short shortcut return w from x to y in t steps with a odd steps.
Put d_w = 2^t, m_w = 3^a, D_w = d_w − m_w (odd) and B_w = d_w y − m_w x.
The paper argument projects the coordinates of the states, inside a
generalized arithmetic progression, perpendicular to a correction vector
F. This produces scalar relations of the form

    d_w h(y) = m_w h(x),    h(x) = D·p(z(x)) − E,                    (3)

with a common odd anchor D. The Lean lemmas give the integer cancellation
and the resulting binary congruence.

## Lean statements

* `cancelAnchor`: if δ ≠ 0, δE = Dα and δ(dy − ax) = (d − a)α, then
  d(Dy − E) = a(Dx − E). This removes the common determinant δ = Δ after
  a functional p with p(F) = 0 is applied to the relation
  Δe_i = D_i A + B_i F.
* `Chain D E n x`: an inductive chain of n edges
  (2b)(Dy − E) = (2k+1)(Dx − E). The edge has an even left factor and an
  odd right factor, matching d_w = 2^t with t ≥ 1 and m_w = 3^a.
* `chainDiv`: a chain of length n gives 2^n ∣ Dx − E. The proof strips
  odd factors with the private lemma `stripOdd`.
* `sameResidue`: for an odd anchor D = 2j+1 and two chains of length n
  with the same anchor, 2^n ∣ x − y. The binary order of the determinant
  does not enter the modulus, which is why projecting before taking
  residues avoids the determinant loss.

This is a Terras-type congruence (odd multipliers are invertible mod
2^n). No novelty is asserted for the arithmetic itself.

## Open obligations

* Confirm that the module builds and passes the axiom audit.
* The step from the orbit to the hypotheses stays on paper: the q-proper
  lift of balanced endpoint relations to box coordinates, and the bound
  of total coefficient mass by q = 12·3^(3g). Check that its outputs match
  the `Chain` edges exactly, including the sign and the case t = 0.

## Scope

The lemmas are pure integer arithmetic and do not depend on the map, so
the mirror and +5 pass. They have no cycle or escape content.
