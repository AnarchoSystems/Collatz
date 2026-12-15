# Few small states on a distinct segment

**Paper proof (PR #166, scheduled result 1).** No Lean. The steps below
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
  log(1 + b/(3y)) of the phase of log y on states above Y. This is the
  input that later rotation-comparison arguments of the same PR need.
