# Which information survives both observations?

[Observation.lean](Observation.lean) works on positive integers. Put
h(x)=floor(log₂ x), and observe h(x),…,h(T^t x). The other observation
is x mod 2^k. This is the shortcut map with one halving on odd inputs.

## What the general machinery predicts

* In a deterministic system with output, two states are behaviorally
  equivalent if every future observation agrees. See Rutten on
  [streams and automata](https://www.sciencedirect.com/science/article/pii/S0304397502008952).
  Refining a partition until it preserves selected properties is also
  studied as [strong preservation in abstract interpretation](https://www.research.unipd.it/retrieve/e14fb267-6a0f-3de1-e053-1705fe0ac030/published-paper-springer.pdf).
* The finest common deterministic information of two observations
  is obtained by connecting outcomes realized together. This is
  the support graph construction underlying [Gács–Körner common
  information](https://wupes.utia.cas.cz/2025/Proceedings.pdf#page=72).
  Here we use no measure or entropy assumption.
* The Collatz parity coding on 2-adic integers is classical. See
  [Bernstein and Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)
  and [Laarhoven and de Weger](https://www.sciencedirect.com/science/article/pii/S001935771300027X)
  on the finite De Bruijn graphs and their limit. A compatible family
  of finite residue classes need not come from a positive integer.

## Checked results for actual positive starts

**Common quotient.** Every function recoverable from either observation
separately factors through x mod 2^min(k,t), and that residue is
recoverable from both (`common`, `shared`). At t=0 the common quotient
is trivial. Each transition reveals exactly the parity decision by
whether h strictly decreases. This recovers the first t low bits by
the parity congruence. To prove maximality when k≥t, take x and y
equal modulo 2^t. Add the same 2^L to both for sufficiently large L.
Their k-bit residues stay unchanged. At each i≤t their heights now agree,
since the added term after i steps is 3^a·2^(L−i) with the same odd
count a, and the old endpoint fits below 2^(L−i). This gives a path
between the two inputs in the common-observation graph.

**Why deterministic lumping fails.** At t=h(x) the observed history
already isolates x among all positive integers (`isolate`). Any
deterministic quotient preserving h must be injective (`faithful`).
Indeed it would predict all these finite histories. This is a
restriction on exact prediction. It allows nondeterministic quotients,
delayed observations and maps that retain less than the full scale.

**A finite compression.** The t-bit residue plus the sum of the t+1
heights is an exact code for the entire history (`exact_code`). Among
starts with the same residue each observed height is nondecreasing
in x, so equality of sums forces equality term by term. Within one
initial binary scale the two heights at each time differ by at most
one, by the positive affine correction. The sums span at most t
increments (`compare`), hence at most t+1 alternatives per residue.
Each history fiber is an interval in one arithmetic progression
(`interval`). Intersect the interval with the next parity class, then
with the next height interval under the corresponding affine map.
No extra classes are needed to update the fiber.

The mirror also separates parity by the sign of the height change
(the odd step at 1 is stationary). For any fixed positive odd
translation, the odd step increases the state. Exact deterministic
prediction of binary magnitude therefore also leaks parity there.
This fact alone cannot distinguish the known adversarial cycles.
