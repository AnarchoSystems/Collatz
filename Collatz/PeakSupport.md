# Prime support before a high point

Write N = 2^k. For a positive start y let M = run y N. The proposed
estimate for the incoming window is

    M ≥ 4^N and M ≥ y  ⇒  N ≤ 4(k+2)r,

where r counts distinct primes in positions 0 through N−1. The endpoint
does not contribute to r. This reverses the height hypothesis of
[R26](MOVING.md#dyadic-prime-count) while retaining the direction of
the orbit. The endpoint comparison forces at least N/2 odd inputs by
`cost_steps`. Every input is at least M/2^N since each step can at
most double. Both facts are needed to bound the selected product below.
