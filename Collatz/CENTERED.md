# A bounded mirror trajectory and uniform expansion

[Centered.lean](Centered.lean) works in Std with integer numerators.
Fix a positive ordinary start n. Write p_i for the parity of x_i=T^i(n).
The changes of coordinates X=2x+1 and Y=2y−1 give

    2 X' = 3^p X + 1,       2 Y' = 3^p Y − 1.

On the right use the parity of y for the genuine mirror map. For a
prescribed ordinary word we can also solve the second equation backwards
over the reals, using the ordinary p_i as inputs. Then parity of Y
is not required, and this distinction matters.

For each finite segment starting at i with length t, set the terminal
Y to 1. Its initial value is back(x_i,t)/3^a, where a is the number
of odd inputs in the segment. The recurrence for back is just
Y_i=(2Y_(i+1)+1)/3^p_i. The checked identity `balance` reads

    3^a X_i + back(x_i,t) = 2^t (X_(i+t)+1).

## Exact scope

The following are equivalent by `Centered.equivalence`.

* Some integer B bounds the initial Y for **all** i and t.
* Some W makes 3^a ≥ 2·2^W on **every** block of length W.

For the forward direction W=4B² suffices. Every suffix contributes
a positive unit to the recurrence. The bound on the suffix converts
this into a lower bound proportional to its numerator. Summing gives
(t+1)2^t ≤ 2B·back(x_i,t) by `linear`. Conversely, chop off W steps
at a time. Each block contracts dependence on the terminal value by
at least a factor two. B=2·2^(W+1) suffices.

On paper this also characterizes existence of one bounded real
solution Y_i≥1 to the driven mirror recurrence for all i. All finite
backward solutions increase weakly with terminal time since both
inverse branches take [1,∞) into itself. Under the uniform bound take
their pointwise limits. Conversely any such solution dominates the
finite ones. Uniqueness among bounded solutions follows from the
block contraction. No real analysis is used in the Lean theorem.

## Adversaries and open question

For ordinary Collatz, `Centered.escape` proves that this condition forces
escape. The +1 term ensures growth at every block boundary, precluding
any repeated state. The mirror has the opposite sign. `Centered.controls`
checks uniform doubling on the cycles through 1, 5 and 17 with W equal
to 2, 18 and 121 respectively. On the factory map 3x+b the corresponding
coordinate 2x+b gives the constant correction +b. Any positive cycle
therefore fails the doubling test, just like ordinary positive cycles.

Can a bounded driven solution coexist with **positive integral** X
for all time? A bounded real solution alone is easy to construct.
Every imposed finite parity pattern can occur and arbitrarily long
all-odd segments occur at starts 2^k−1. A useful exclusion needs the
single fixed start across unbounded time. One test is to compare
recurring mirror words with the height of X when a repeat starts.
If a parity segment starting at x agrees with the mirror starting
at y for t steps, then 2^t divides x+y. This simple test can only
help for matches longer than log₂(x+y).

This concerns uniformly expanding escape only. Even exponential growth
along a subsequence need not give the uniform block condition by the
arguments here. The other cases are unbounded backward values on an
escape, and a nontrivial ordinary cycle. Neither has been excluded.

## A closed factor-three envelope

[Envelope.md](Envelope.md) excludes escape satisfying
c R^i ≤ xᵢ ≤ 3c R^i eventually, with fixed c > 0 and R > 1.
The checked integer theorem `Envelope.tail` rules out the associated
cross inequalities on every escaping tail. Passing from real bounds
to those inequalities is a paper deduction. Uniform expansion alone
does not supply the required upper envelope.
