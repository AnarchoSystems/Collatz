# The logarithmic loss from pairwise gcd bounds

For arbitrarily large dyadic N there are positive integers z₀,…,z_{N−1}
coprime to 6, with X = z₀, satisfying

    4^N ≤ X < 125 · 4^N,
    X/2^i ≤ zᵢ ≤ 2^i X,
    gcd(zᵢ,zⱼ) ≤ 2^(j−i) for i < j,

whose union of prime supports has size Θ(N/log N). This is an informal
extremal result about the inequalities used in [R26](../Collatz/MOVING.md#dyadic-prime-count).
The integers do not have to form an orbit.

## Lower bound

Even with 3 in place of 2 in the gcd bound, fix p and put
E = maxᵢ vₚ(zᵢ). At level e ≥ 1 two occurrences of p^e are at least
e log₃ p positions apart. The total log₃ mass of p is at most

    log₃ p · Σ_{e=1}^E (1 + N/(e log₃ p)) = E log₃ p + N H_E.

Here H_E is the harmonic sum. Both E and E log₃ p are O(N) from
the upper height bound. Every zᵢ exceeds 2^N, so summing over primes
forces Ω(N/log N) primes. The same argument works if a fixed positive
fraction of positions is selected and the gcd bound holds on those pairs.
