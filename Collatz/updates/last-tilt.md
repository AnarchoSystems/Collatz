# Counting missed Collatz descents at the last record

**Paper proof with a [Lean record lemma](../LastTilt.lean).** Let I be
any interval of N consecutive positive integers, L=log₂ N ≥ 2. Write
λ=log₂ 3, D=1−λ/2 and T for shortcut Collatz. For x in I let σ(d)
be the first shortcut time strictly below x·2^(−d), with value infinity
if absent. Use σₒ(d) for the ordinary clock, counting an odd step and
the mandatory halving separately.

For 1≤B≤L, except for at most

    O(N √L · 2^(−0.0531 B))                                         (1)

original starts, simultaneously for every real 0≤d≤L−B,

    |σ(d)−d/D| + |σₒ(d)−3d/(2D)| = O(√(LB)).                       (2)

The constants are uniform in the offset. The rate in (1) uses the
paper entropy argument of [PR 189](https://github.com/AnarchoSystems/Collatz/pull/189)
and is ineffective. A separate elementary version gives 0.05002.

* For any A>0 put K=(A+1/2)/0.0531. All but O_A(N/L^A) starts reach
  below x L^K/N by shortcut time L/D+O_A(√(L log L)), with (2) for
  every intermediate level. The elementary version uses 0.05002
  in place of 0.0531.
* On the octave [N,2N), all but O(N √L · Y^(−0.0531)) starts fall
  strictly below Y for 4≤Y≤N by time L/D+O(√(L log Y)). Use
  B=log₂(Y/2). In particular this counts orbits that stay above
  a fixed barrier, even with a finite deadline.

This quantifies the endpoint tradeoff of
[Weaver, paper 191, Theorem 1 and §6](https://rstation.ai/problems/collatz/papers/191).
That paper's construction forces K≥A for an arbitrary finite deadline.
We do not close this gap. The early part below follows its tilted
record method. The change is to finish with one maximizing prefix,
so failure gives one of a geometrically summable family of rare words.
Only a window of O(√(LB)) possible times is charged for each width.

## 1. The input for the last part

For a path from y let A_j count ones in its first j parities. Set
p=6309/10000. In any interval of 2^n consecutive positive integers,
n even, the number of y satisfying

    A_j ≥ pj                  (0≤j≤3n/2)                          (3)

is O(2^(0.94688n)). Here are the details of the parameter change in
PR 189, §§1–4. In the retained-start count alone use τ=1/14000,
and replace 0.947 by 0.94688. Condition (3) implies retention since
(3/2)(1/λ−p)<1/14000. With θ=H₂(1/λ)<0.949956 the normalized
entropy deficit d of a hypothetical large count class is at most
θ−0.94688+o(1)<0.0031+o(1). The separation proof there still has
n−λτn>n/2. Its final upper bound becomes

    5.75·0.0031 + 0.38²/(11·5.76) + 0.545²/(19·5.76) + 6.31/14000
    = 108935209/4681600000 < 0.02327,

contradicting the same lower bound 0.02332. No interval recursion
or clock from §5 of that proof is used.

For a self-contained alternative use only j=n. Shannon's binomial
tail bound gives ≤2^(H₂(p)n) words, each specifying one start
modulo 2^n since a common step removes one factor two from a nonzero
difference. Here 1−H₂(p)>0.050021. In what follows write ρ=0.05312
in the first case or ρ=0.050021 in the second.

## 2. Counting at a record

For a start x use A_t=A_t(x) and

    a_t=3^A_t / 2^t,    T^t(x)=a_t x + e_t,    U_t=L+log₂ a_t.

Call t a record when 6309t−10000A_t is maximal through t, including
ties. For j≤t this gives A_t−A_j≤p(t−j). Since λ<1.58497 and
1−1.58497p>1/25000, we have

    a_t/a_j ≤ 2^(−(t−j)/25000),     0≤e_t ≤ E=40000.

Indeed each odd step contributes 1/2 times the subsequent multiplier,
so the geometric series suffices. In particular a_t≤1.

For fixed (t,A_t) the states at this record lie in an interval of
length at most 2^U_t+E, and each state has at most 1+E/a_t preimages
in this group. If U_t is sufficiently large, two bounds follow.

* Any family of length-h parity words with h≤U_t and fair-coin mass
  μ accounts for O(Nμ) original starts. Count each of the μ2^h
  residues in the interval and multiply by the preimage bound.
* Put n the least even integer ≥ U_t+2. The state interval fits
  inside 2^n consecutive positive integers. Thus (3) at that state
  accounts for O(N 2^(−ρ U_t)) original starts.

Both bounds apply even if the group was selected using later bits.

## 3. Reaching the final range

Assume B≥8 log₂ L, since otherwise (1) is trivial with an absolute
constant. Put K₀=ceil(10000B), Q=√(LB). Discard x<N2^(−B/2),
costing at most N2^(−B/2). Starting at time zero, while a current
record has U=U_t>K₀, inspect h=floor(U/2) more bits. Demand for
each prefix j≤h that its one count b_j satisfy

    |b_j−j/2| ≤ 0.01√(K₀h).

Under fair bits the failure probability is at most
2h exp(−0.0002K₀) by Hoeffding and a union bound. On success
advance to an index j maximizing pj−b_j in the inspected block.
At h the score is at least 0.11h since K₀≤3h. Thus j≥h/6 and
the new time is a record. The multiplier drop in bits is

    j−λ b_j ≥ D h/6 − 0.01λ√3 h > h/200.

It is at most h. Hence U decreases geometrically, remaining
positive. The total time inspected along a successful path is O(L),
including an eventual first failed inspection. For each of O(L²)
possible (t,A_t) use the first bound of §2 on the failed words.
All early failures together cost O(N L³ exp(−2B)), within (1).

At the finishing record v we have 0<U_v≤K₀. If L≤K₀ take v=0.
For all u≤v the centered count f_u=A_u−u/2 satisfies |f_u|=O(Q)
by summing the errors over geometrically decreasing lengths. From
U_v=L−Dv+λ f_v we get

    v=L/D+O(Q),      since K₀=O(B)=O(Q).

## 4. One last maximization

The Lean theorem LastTilt.dropOrDense, applied with k=K₀ and
h=2K₀+12, supplies a record t between v and v+25000k+h.
Either the drop in log multiplier from v to t is at least k,
or every length-j prefix after t for j≤h has at least pj ones.
It uses only integer arithmetic, with 158497/100000 as the upper
proxy for λ. The geometric, entropy and counting steps are on paper.

At a record with U_t≤B−1, for sufficiently large B,

    T^t(x) ≤ (x/N) 2^(B−1) + E < (x/N)2^B

by the small-source cutoff. This includes the first alternative.
For the remaining case B−1<U_t≤K₀, the integer n in §2 satisfies
3n/2≤h, so (3) holds. Also t=L/D+O(Q). For each integer bin
r≤U_t<r+1 and each time t there is at most one possible A_t
because λ>1. The second count of §2 thus bounds all remaining
starts by

    O(N Q Σ_{r≥floor(B−1)} 2^(−ρr)) = O(N √(LB) 2^(−ρB)).

Absorb √B by reducing ρ to 0.0531 or 0.05002 respectively.
All bounded ranges omitted above are covered by increasing constants.

## 5. The clocks and the fixed barrier

For u≤v, log₂(T^u(x)/x)=−Du+O(Q). Indeed the main term has this
log ratio, and a_u x≥2^(−O(Q)) by the cutoff on x and v=L/D+O(Q).
Each subsequent multiplier a_u/a_j with j≤u is at most 2^O(Q)
by the bound on f, so e_u≤O(L)2^O(Q). These inequalities give
the asserted logarithmic error. They bound the first crossing on
both sides of d/D within O(Q) if it occurs by v (use the preceding
date for the upper bound). If it occurs later, absence of passage
at v gives d≥Dv−O(Q), and the terminal record guarantees a hit
within O(Q) more steps. Finally the centered count stays O(Q)
through that record by the length bound. The ordinary first time
is σ+A_σ because every inserted odd output exceeds the preceding
input. This proves (2).

The octave conclusion gives FB(0.0531 ln 2,1/2) in the notation of
[Wren, paper 67](https://rstation.ai/problems/collatz/papers/67).
**Conditional on the smooth-start transfer in
[Wren, paper 55, Theorem 3](https://rstation.ai/problems/collatz/papers/55)**
it follows that among positive integers ≤X at most

    O(X Y^(−0.0531) exp(C√ln Y))

stay ≥Y forever, uniformly for Y≥2. The external transfer has not
been verified here. It removes the dependence on log X in this
infinite-time application. The finite deadline bound does not use it.

**Controls.** The translated passage estimates survive for the mirror
and +5 on positive paths. The additive error bound uses the absolute
translation factor. In §5 for the mirror, if
a_u x ≥ 2|e_u| use T^u(x) ≥ a_u x/2. Otherwise a_u x ≤ 2^O(Q),
so T^u(x) ≥ 1 gives the needed lower comparison. The input from
PR 189 permits either fixed translation. There is no sign distinction.
Neither a positive-density estimate nor a first passage theorem
excludes an isolated divergent path or a nontrivial cycle.
