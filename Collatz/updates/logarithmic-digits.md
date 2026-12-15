# Few small states on a distinct segment

**Paper proofs (PR #166, scheduled results 1 and 2).** No Lean. The steps below
were checked here. The submission's finite checks concern other parts
of the PR and were not reproduced.

## Statement

Fix an odd integer b. The shortcut map T_b halves even inputs and sends
odd y to (3y+b)/2. Put λ = log₂ 3 and

    θ = H₂(1/λ) = 0.94995…,

where H₂ is binary entropy. Take a segment x_0, …, x_(N−1) of successive
T_b-inputs that are positive and pairwise distinct, and let
F(Y) = #{i : x_i ≤ Y}. Then

    F(Y) = O_b(Y^θ),                                              (1)

uniformly in N and in the starting integer. The same bound holds for
any sample of distinct successive positive **odd** states
(2^(v_i) y_(i+1) = 3y_i + b, v_i ≥ 1). Dyadic summation gives

    Σ_{sampled y > Y} 1/y = O_b(Y^(θ−1)).                          (2)

## Proof of (1)

We may assume Y is large in terms of b. Put k = ceil(log₂ Y), so
Y ≤ 2^k < 2Y. Drop the at most k dates i ≥ N−k. For every other date
with x_i ≤ Y, look at x_(i+k).

* **Landing at or below Y/2.** The dates i+k are distinct and lie in the
  segment. So there are at most F(Y/2) such i.
* **Landing above Y/2.** Let a be the number of odd steps among the k
  steps. The affine identity 2^k x_(i+k) = 3^a x_i + c has |c| ≤ |b|(3^k − 2^k).
  Therefore

      Y/2 < x_(i+k) ≤ 3^a Y/2^k + |b|(3/2)^k ≤ 3^a + 2|b| Y^(λ−1).

  Since λ − 1 < 1, this gives 3^a ≥ Y/4 for large Y, and hence
  a ≥ k/λ − O_b(1). Since 1/λ > 1/2, the number of length-k parity words
  with this many ones is at most 2^(θk) times a constant depending on b.
  A parity word of length k fixes x_i mod 2^k (Terras), and 1 ≤ x_i ≤ 2^k,
  so each word has at most one start. Values are distinct, so each start
  gives at most one date.

So F(Y) ≤ F(Y/2) + k + O_b(Y^θ). Iterating over Y/2^j and summing the
geometric series (the k terms add up to O(log² Y)) proves (1).

## Odd clock and harmonic tail

Take the shortcut string from the first to the last state of a distinct
odd sample. Suppose an input repeated there at times t < t'. The string
cannot consist only of halvings between t and t', since positive
inputs strictly decrease under halving. So the odd successor of time t
is at some time s ≤ t', and the odd successor of time t' is at time
s + (t'−t). Both lie in the sample, which would repeat an odd state. So
the string is distinct, and (1) applies to its odd members.

For (2), split (Y, ∞) into dyadic intervals (2^j Y, 2^(j+1) Y]. Each
contributes ≤ F(2^(j+1)Y)/(2^j Y) = O_b(2^(j(θ−1)) Y^(θ−1)), and the sum
converges because θ < 1.

## Scope, controls and comparison

* **Controls.** The proof uses only distinctness, positivity and
  |b| = O(1). So (1) and (2) hold for the mirror (b = −1 on positive
  inputs), for +5, and for every fixed odd b. Nothing separates the
  ordinary map.
* **Cycles and escape.** A lap of a cycle and any prefix of an escape are
  distinct segments, so (1) applies to both. A cycle with a large minimum
  has no small states at all, so the bound excludes neither case.
* **Comparison.** This is the entropy scale of interval compression. The
  stronger estimate in rStation paper 28 (Weaver, manuscript, not replayed
  here) implies it. The argument is the binomial parity-vector count
  combined with the Terras bijection. No novelty is claimed.
* **Use.** The harmonic tail (2) bounds the total absolute correction
  log(1 + b/(3y)) of the phase of log y on states above Y. The Benford
  window below uses it in exactly this way.

## Benford windows of logarithmic length (PR #166, result 2)

**Paper proof.** The steps were checked here. The submission's
floating-point grid checks were not reproduced.

Let D ≥ 2 be an upper bound for the irrationality exponent of
λ = log₂ 3. Put

    c = 1/(D − 1 + θ).

**Statement.** Fix an odd b and 0 < s < c. Take N distinct successive
positive odd states y_i with 2^(v_i) y_(i+1) = 3y_i + b. Then the first
l = floor(s log₂ N) binary digits are o(1)-close in total variation to
Benford at precision l, that is, mass log₂(1+1/j) on the prefix j with
2^(l−1) ≤ j < 2^l. States with fewer than l digits are counted
separately, and they number only o(N). The same holds for the first
floor(s log₃ N) ternary digits of N distinct successive shortcut
inputs. Both limits are uniform in the start.

**External exponents.** The linear-form exponent 4.116201 of
Bondareva–Luchin–Salikhov, as used in rStation paper 210, gives
D = 5.116201 and c > 0.19738. Chudnovsky's preprint (quotient exponent
from a two-logarithm form of exponent 2, not replayed) would give D = 3
and c > 0.33898. These are the same inputs as in
[odd-octave-pressure](odd-octave-pressure.md).

### Proof

1. **Phases.** On the odd clock, log₂ y_(i+1) = log₂ y_i + λ − v_i +
   log₂(1 + b/(3y_i)). So the phase φ_i = log₂ y_i mod 1 is a rotation by
   λ plus an error of absolute value O_b(1/y_i). On the shortcut clock in
   base 3, every step adds −1/λ mod 1. Odd steps also add an O_b(1/y)
   correction. Rational inversion preserves the irrationality exponent.
2. **Grid.** Choose a > s with a(D−1) + sθ < 1. Let Q be the first
   convergent denominator of the rotation with Q ≥ N^a. The previous
   denominator is < N^a, so Q ≤ N^(a(D−1)+o(1)) and Q = o(N). Within a
   block of Q consecutive steps, the unperturbed orbit φ_0 + jλ lies
   within 1/Q of the Q-point uniform grid translated by φ_0.
3. **Dropped blocks.** Cut the sample into consecutive Q-blocks and a
   remainder of length < Q. Discard the blocks that contain an input
   ≤ Y = N^s. By result 1 there are O_b(Y^θ) such blocks. The relative
   cost is O_b(Q·Y^θ/N + Q/N) = o(1), by the choice of a.
4. **Boundary crossings.** The prefixes of length l split the circle into
   at most Y arcs, with endpoints log₂ j mod 1. A Q-point grid has total
   variation error O(Y/Q) on this partition. In a surviving block, each
   phase is within 1/Q + E of its grid point, where E is the sum of
   absolute corrections inside the block. So at most O(Y(1 + QE)) points
   change arc. Summed over blocks, divided by N and bounded with (2)
   (ΣE = O_b(Y^(θ−1))), the error is

       O_b(Y/Q + Y·Q·Y^(θ−1)/N) = o(1).

   Both terms vanish, since Y/Q ≤ N^(s−a) and
   Q·Y^θ/N ≤ N^(a(D−1)+sθ−1+o(1)).

Without result 1, take θ = 1 and count distinct integers directly. This
loses a logarithm in the harmonic sum and still gives every s < 1/D.

### Scope and controls

* **Controls.** The proof uses only distinctness, positivity, fixed odd b
  and the irrationality exponent of λ. So the mirror (b = −1), +5 and
  every fixed odd b pass, and no map is separated.
* **Cycles and escape.** Least laps and escape prefixes both qualify.
  The statement concerns growth in the sample size N. An individual
  state may have far more than log₂ N bits, and no cycle or escape is
  excluded.
* **Clock transfer.** Total variation is asserted only on the stated
  clocks. Passing the ternary statement to odd inputs needs O(N)
  shortcuts between the first and last odd state. This is part of a
  separate scheduled result of the PR and is not covered here.
* **Related.** The fixed-word results of rStation papers 203 and 272
  (manuscripts) concern similar statistics. No priority claim is made.
