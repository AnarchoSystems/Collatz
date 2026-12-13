# Concentration bounds versus complete cancellation

**Attempted inference.** A nontrivial b = 1 cycle of length t and weight a
is a word with D ∣ C(w), D = 2^t − 3^a. Bound the number of words with
C(w) ≡ 0 mod D by concentration (Lagarias 1990 Thms 4.1–4.2, proved in
Lean in the Merle stack) and hope the bound drops below 1.

**Result (elementary, not in Lean).** Every bound of this type is at
least 1 in the cycle range.

* Thm 4.1 gives at most (m+1)·2^(t−m) words, with 3^m ≤ D < 2^t. So
  m ≤ φt with φ = log₃ 2, and the bound is at least 2^((1−φ)t) > 1.
* The "at most t+1" regime needs a modulus above 3^t. D < 2^t is never there.
* Even Lagarias's Equidistribution Conjecture, poly(t)·max(1, 2^t/q),
  gives poly(t) ≥ 1 at q = D.

So concentration controls *partial* cancellation, that is large gcd(D,C)
or small b on average. It cannot exclude a single word with b = 1. The
expected number of such words, summed over t, is the classical heuristic
for finitely many cycles (Lagarias 1985 and 1990, §3.5). It is not a proof.

**Where it stops.** Excluding complete cancellation needs an exact
arithmetic input, a reason the residue 0 mod D is missed **exactly**.
Concentration estimates (upper bounds on fibers) are blind to it, and
lower-bound sieves such as A5 go the other way. The same holds for the
mirror: the 3x−1 cycles are words with complete cancellation at b = −1,
consistent with every concentration bound.

**Literature.** Known in spirit. Lagarias 1990 states the Equidistribution
Conjecture as giving only average and heuristic consequences for cycles,
and the bounds are his.
