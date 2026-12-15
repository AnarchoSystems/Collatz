# How narrow can a window of Collatz starts be?

**Paper result conditional on a recent preprint estimate.**
All logs are binary. Use T(x)=x/2 on even inputs and (3x+1)/2 on
odd inputs. Write λ=log 3, D=1−λ/2 and ||·|| for distance to ℤ.

For an integer floor R≥1 let L_R(x) be the first iterate ≤R (time
zero allowed), with a distinct symbol for never entering. Let P_R(t,w)
be its law for a uniform integer in

    [X,(1+w)X),     X=R 2^t,    0<w≤1.

Use only nonempty windows. TV is supremum over events. The question
is whether moving the starting window still matters after a large drop.
The answer for hard interval endpoints detects rational approximations
to λ, even though no clock is included in the observed outcome.

## Statement

For each R there is a law μ_R, also the natural-density law from
[1,Z] as Z tends to infinity. For each fixed w, convergence to μ_R
as t tends to infinity is uniform in R. For any a≥1 the following
are equivalent (constants may depend on a and the Diophantine constant):

    inf_{q≥1 integer} q^a ||qλ|| > 0,                              (A)
    TV(P_R(t,w),μ_R) ≪ 1 / (w t^(1/(2a)))    for t≥1, R≥1, 0<w≤1     (B)


In particular let b=limsup log(1/||qλ||)/log q. The supremum of
γ≥0 allowing uniform convergence for w≥t^(−γ) is 1/(2b), with
1/∞=0. For every larger γ there are two windows at the same floor,
both with w≥t^(−γ) at their respective heights, whose landing laws
have TV distance >0.9. This does not decide convergence at the endpoint.

## One-step comparison

Use [Younso, §4.1 (8), 14 December 2026](https://hexagonmath.org/pdf/2612.01860v1#page=4)
as an external hypothesis. Specifically on any positive interval of
length 2^h, the sum of p(y)g(T^h y) over integers is O_A(2^h h^(−A))
for h a positive integer, p a mean-zero period-three mark of modulus
≤1 and |g|≤1. See also [the signed input in PR 192](https://github.com/AnarchoSystems/Collatz/pull/192)
and [Wren's smooth-start work](https://rstation.ai/problems/collatz/papers/7)
for related passage estimates.

Fix any landing event E and put H(t)=P_R(t,w)(E). For
s=min(t,log(wX)) large,

    H(t) = (H(t−1)+H(t−1+λ))/2 + O_A(s^(−A)).                    (1)

Indeed even inputs halve onto the first interval. Odd inputs map
onto the second shifted by 1/2 and restricted to 2 mod 3. Endpoint
and normalization costs are O(1/(wX)). Remove the restriction using
p=(3·1_{2 mod 3}−1)/2 on consecutive blocks of length 2^h with
h=floor(s/2), losing O(2^h/(wX)) on the remainder. For the test
g(y)=1_{L_R(y) in E}, g(T^h y)=g(y) throughout the second interval
since even h successive halvings stay above R. This proves (1).

Iteration down to any d<t with s(d) large gives

    H(t) = E H(V_S) + O_A(s(d)^(−A)),                             (2)

where V_j=t−j+λJ_j, J_j counts ones in j independent fair bits,
S is first passage to ≤d and d−1<V_S≤d. Indeed drift is −D,
so S is finite almost surely. Each unit strip has bounded expected
visits uniformly in the initial height: after first entry, a return
j steps later requires displacement ≥−1, exponentially unlikely in
j by the binomial tail. Sum (1) with exponent A+2 over strips
(s(u)=u+constant), or first stop at a finite horizon and pass to
the limit by bounded convergence.

## Upper bound with no exponent loss

Set z=t−log(1/w), F(z)=H(t). Then s≥z. For fixed w let Ω(u)
be the supremum of |F(v)−F(v')| for v,v'≥u, over R and E with
the same R,E in each pair. For large u, (2) bounds Ω(u) by the
supremum of the oscillation on [u−1,u] plus O_A(u^(−A)).

For v≥3u/4, iterate (1) n=floor(u/4) times from v and v+λ.
All arguments stay ≥u/2. Comparing the two binomial averages gives

    |F(v+λ)−F(v)| ≪ u^(−1/2) Ω(u/2) + O_A(u^(−A)).

Indeed their weights differ by one index shift and have total
absolute difference twice the maximum binomial mass. Subtract a
common constant F(u/2) before applying this bound. Equation (1)
at v+1 gives the same bound for the unit shift.

Let q be the largest convergent denominator of λ at most M, with
1≪M≤√u. For any h in [0,1] there are 0≤j<q and an integer i
of size O(M) with |jλ−i−h|≤2/q: the convergent numerator permutes
the grid modulo q and the approximation costs ≤1/q. Compare two
points of [u−1,u] separated by h using j shifts by λ and unit
shifts, staying above 3u/4 for large u. A residual translation r
of size ≤2/q changes F by O(|r|/w+2^(−3u/4)) by counting the
symmetric difference of the windows (their lengths are R 2^v).
Thus, enlarging the input exponent as needed,

    Ω(u) ≤ C M u^(−1/2) Ω(u/2) + C/(wq) + O_A(u^(−A)).            (3)

Take M=floor(c√u) with c small enough that the first coefficient
is ≤1/4. Since λ is irrational, q tends to infinity. Taking limsups
gives convergence for each fixed w. The limits at each R agree
for all w: write [1,Z] as successive intervals of ratio 1+w
going backwards from Z, up to endpoint rounding. Any fixed number
of these windows have the same limiting law for this w, and the
remaining fraction is at most (1+w) to the negative of that number
in the limit. This proves the natural-density assertion.

Under (A), q≫M^(1/a) since ||qλ|| is smaller than the reciprocal
of the next denominator. With β=1/(2a), iterate (3) until u is
bounded, using Ω≤1 and 2^β/4<1. This gives Ω(u)≪u^(−β)/w.
For w≥t^(−β) and t large, z≥t/2. Smaller w need only TV≤1.
This proves (B).

## Converse via the actual integer landing phase

Take large integers q with δ=||qλ||≤1/q. Put

    t=floor(10^(−10) δ^(−2)),  w=1/(100q),  R=ceil(q log q).

Compare starts at heights v=t and v=t+1/(2q). We show the phase
q log(L_R/R) modulo one concentrates in disjoint arcs for the two
laws. A miss belongs to neither arc. Only the final short stretch
will use exact parity periods of integers.

Apply (2) from v down to d=floor((log log q)/20). Here wR≥1
eventually, so s(d)=d. In the mixture on the right, with probability
at least 0.99 for large q,

    S≤10t,     |J_S−t/(2D)| ≤ 200√t.

Indeed the centered counts J_j−j/2 stay within 20√t up to 10t
except with probability ≤10/1600 by Kolmogorov's maximal inequality.
Then V_(10t)<d and D S=v−V_S+λ(J_S−S/2), giving the bound
since d=o(√t).

Given this stopped word, sample a fresh integer y in the window
at V_S. Its length is ≥(log q)2^(d−1)/100. Its first 10d parity
bits are within o(1) in TV of fair bits, by splitting into periods
of length 2^(10d) and bounding the remainder. Parity words biject
with residues by induction: adding 2^k preserves the first k bits
and flips the next, as the k-th iterate changes by an integer power
of three (including 1). With probability 1−o(1) the floor is hit
within 10d steps. Otherwise all pre-step inputs exceed R, so each
odd step adds at most 1/R to the log beyond the linear multiplier.
The log height after 10d is then at most

    d+1−10d+λJ'_(10d)+10d/R,

negative with probability 1−o(1) by the fair binomial bound,
where J' counts the new odd steps. This contradicts a miss through
that date.

At the hit, with k≤10d new odd steps, reduction modulo one gives

    q log(L_R(y)/R) ≡ qv + (qλ−nearest_integer(qλ))(J_S+k)
                       + e,     0≤e≤q log(1+w)+10qd/R.

All whole time steps vanished. Thus the phase is within 1/16 of

    qv + (qλ−nearest_integer(qλ)) t/(2D)

on the circle, since 200δ√t≤0.002, 10δd=o(1) and e≤0.015+o(1).
The centers differ by half a turn. By (2) each original law assigns
>0.97 to its own arc for large q. The distance is therefore >0.9.

By (B) and the triangle inequality, t^(1/(2a))≪q, giving (A)
on these q. For δ>1/q the required bound is automatic, and finitely
many small q cause no problem. Finally for γ>1/(2b) choose
1/(2γ)<a'<b and infinitely many δ<q^(−a'). Then w≥t^(−γ)
eventually. The forward exponent assertion follows by taking a>b
when b is finite, and fixed-width convergence covers γ=0.

## An unconditional version of the obstruction

If one allows R=2^(20t), the same >0.9 separation needs no signed
estimate. Now the two original windows themselves have length much
larger than 2^(10t), so their first 10t bits are fair up to o(1)
in TV. On the same maximal-inequality event as above the actual
hit time τ is ≤10t: the total log correction before hitting through
that date is at most 10t/R, insufficient to offset the negative
linear drift. The actual hit height lies in (−1,0] on the log scale
relative to R. Hence Dτ equals v minus that height plus the initial
window offset, λ times the centered count, and the log correction.
This gives |J_τ−t/(2D)|≤200√t as before. The same phase computation
with J_τ replacing J_S+k and 10qt/R replacing 10qd/R proves the
separation. Thus even the necessity of (A) for a uniform bound (B)
with *any* choice of reference laws depending only on R is elementary.

## Scope

The obstruction uses growing floors, and says nothing against faster
convergence for a particular fixed floor. The affine phase argument
also works with bounded changes such as 3x−1 or 3x+5 above a large
floor, allowing signed errors and assuming the corresponding signed
comparison for the transfer. It cannot distinguish those dynamics
from 3x+1. In particular a limiting mass on a cycle basin is allowed,
and a divergent orbit could be invisible in density. Neither cycles
nor escape are ruled out.
