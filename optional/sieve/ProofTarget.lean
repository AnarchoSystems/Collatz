import Sieve.ReferenceCollatz
import Collatz.Core

-- A separate library (`lake build ProofTarget`), outside the default build.
-- Supply Collatz.proof : Collatz.Conjecture in the research tree and import
-- its module here when a complete proof exists.
theorem verifiedCollatz : ReferenceCollatz.Statement :=
  ReferenceCollatz.equivalent.mp Collatz.proof

#print axioms verifiedCollatz
