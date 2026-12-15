# How many odd steps can lie in long periodic stretches?

**Paper theorem (PR #169).** The onset is qualitative and there is no Lean
certificate. Logs are binary, λ = log 3 and β = λ − 1. T is the shortcut
map, x_t is the input at time t, and A_N is the number of odd inputs
before N.

## Statement

Fix ε > 0 and a finite list of periodic binary sequences, with phases. In a
prefix [0,N) of an escaping positive orbit, mark every interval [s,t) whose
parity word agrees with a listed sequence and whose number of ones is at
least ε log x_t. Let B_N count the odd dates in the union of the marked
intervals, each counted once. Then

    limsup B_N / A_N ≤ β/λ = 1 − log₃ 2 < 0.3691.                 (1)

The same bound holds, up to o(1), on a circular lap of a cycle as its
minimum tends to infinity. Examples include odd runs of length comparable
to the bit length at their end. Arbitrarily many shorter runs are allowed,
and no height profile is assumed.

## Joint prime-power estimate

Fix a finite set P of odd primes containing 3. Fix finitely many distinct
rational centers c with a common positive odd denominator D. At each date
observe every nonzero odd z = D(x_t − c). At the final date N only, one
nonzero even observation is also allowed. For each observation and each
p ∈ P, count v_p(z) log p when this is at least ε log x_t, and 0 otherwise.
Let W be the sum over dates 0..N, primes and centers. On escape,

    W ≤ β A_N + o(A_N).                                         (2)

The one-lap version uses a half-open lap and no even exception. For
example, c = 0 measures large prime powers dividing odd inputs, and c = −1
measures those dividing even inputs plus one. This is a fixed-prime
counterpart of the radical questions in [Moving](../MOVING.md). It says
nothing about growing prime sets.

### Local estimate

Take a window of L ≤ Cn steps from x with n = log x, and suppose all
observed heights are at least δn. Then

    W_window ≤ n + β a_L + o(n).                               (3)

Set M_t = 2^t/3^(a_t) and X = M_t z. For two observations with gap k and b
intervening odd steps, F = 2^k z_j − 3^b z_i is nonzero, because v₂(X)
records the date. It satisfies

    |F|/2^k ≤ K(k+1)(3/2)^b.                                    (4)

Observations counted at the same prime must therefore be Ω(n) apart, so
only O(1) observations are counted. Suppose (3) fails by a fixed multiple
of n. Then:

1. Stabilize the counted observations, their order and their primes, and
   all rational linear relations among the X.
2. Choose a basis H containing the observations counted at 3. Use the
   coordinates of H at 2 and 3. At each p ≥ 5, use the coordinate forms of
   a basis extending the observations counted at p. At ∞, use the first
   member of H followed by successive time-ordered differences.
3. The bound (4) and |X| ≤ M_t K(L+1) x (3/2)^(a_t) make the product of
   form norms at most (K(L+1))^dim H · x (3/2)^(a_L) 2^(−W_window).
   This is exponentially small at height 2^O(n).
4. The S-adic Subspace Theorem then gives a fixed relation infinitely
   often, which contradicts stabilization.

No small-sum lemma is needed, unlike
[translates-and-defects](translates-and-defects.md). The source for the
Subspace formulation is rStation paper 173, §2 (manuscript).

### Amortization

Write h_t = log x_t. On a high tail, the total variation of h is
V ≤ h₀ + 2N, and N ≤ 2A_N + h₀.

* Fix q ≥ 3 and take log-height boundaries 2^j with j in one residue class
  mod q, choosing the class whose clipped variation is ≤ 2V/q.
* Move between bands [b, 2^q b), changing band on exit from
  [b/2, 2^(q+1) b]. The starting heights of all stays sum to
  ≤ h₀ + 12V/q.
* Cut each stay into chunks of ceil(q 2^q b) dates. The extra starting
  heights cost ≤ 2(N+1)/q.
* Apply (3) in each chunk. This gives
  W ≤ βA_N + 2(h₀ + 12V/q + 2(N+1)/q).

Let N → ∞ first and then q → ∞. For cycles, repeat the lap many times and
divide by the number of laps. No ratio of minimum to period is assumed.

## From periodic stretches to (2)

A period of length l with a ones has a rational fixed point c of its branch
composition. The denominator of c divides 2^l − 3^a, so it is odd and prime
to 3. Along a matching segment, the difference from the phase point is
multiplied by 3^b/2^k.

* Extend each marked interval rightward to its first mismatch, or to N.
  At a mismatch the predicted-phase observation is odd. At N keep only the
  longest interval, which uses the single even exception.
* The endpoint observation has 3-valuation at least the extended odd
  count b. The growth bound log x_end ≤ r/ε + b − r ensures that (2), with
  threshold λ min(ε,1), counts at least λb.
* Every match terminates, because an infinite match would force the start
  to equal the rational phase by 2-adic contraction. On cycles, extend
  around the circular word.

## Scope and open questions

* **Cycles and escape.** The bound constrains both, and excludes neither.
  A counterexample could avoid long periodic stretches entirely.
* **Controls.** The argument works for any fixed odd translation on high
  positive orbits, including the mirror and +5. It has no sign
  discrimination.
* **Open.** Is there a comparable charge for irregular stretches with no
  fixed rational phase? Compare [local-repeats](local-repeats.md) and
  [mechanical-arcs](mechanical-arcs.md). An effective onset is also open.
* The submission reports checks of 1530 rational phases on three maps and
  of the crossing charge on 700 synthetic walks. These were not reproduced
  here.
