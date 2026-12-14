# Counting primes before an odd peak

For [issue 29](https://github.com/AnarchoSystems/Collatz/issues/29), consider
positive odd phases with 2^aᵢ Xᵢ₊₁ = 3Xᵢ + 1 and aᵢ ≥ 1. Take
M = X_N > 1 maximal over indices 0 through N. Let r count the distinct
prime factors of these N+1 values, including the endpoint.

Under `Diophantine.ABC 1 B`, the target bound is N ≤ 16r whenever
9^N ≤ M and (36B · 2^N)² ≤ M. The extra information beyond the
[abstract gcd model](../obstructions/DyadicGap.md) is a lower bound
on the product of squarefree radicals. The model constrains sizes
and pairwise gcds and imposes no such lower bound.
