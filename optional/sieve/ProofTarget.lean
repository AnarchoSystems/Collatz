import Sieve.ReferenceCollatz
import Collatz.Core

-- This is intentionally outside the normal library build.
-- Supply Collatz.proof : Collatz.Conjecture in the research tree and import
-- its module here when a complete proof exists.
theorem verifiedCollatz : ReferenceCollatz.Statement :=
  ReferenceCollatz.equivalent.mp Collatz.proof

#print axioms verifiedCollatz
