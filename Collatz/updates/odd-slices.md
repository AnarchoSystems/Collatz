# Odd ancestors and the ternary density at an integer source

Paper argument. Can the limiting test in
[PR 214 §6](https://github.com/AnarchoSystems/Collatz/pull/214)
contain a positive integer on the diagonal? Here is a necessary
local property at **every** such point, with an exact tail formula.
It concerns changes in the ternary coordinate alone.

For the shortcut T (halve even, send odd to (3x+1)/2) write
y_t=T^t x, a_t for the number of odd steps and g_t=3^a_t/2^t.
For a ternary integer Y write G(Y) for the supremum of 3^b/2^j
over legal reverse paths of length j with b odd steps, including
the empty path. Reverse even doubles and reverse odd sends Y to
(2Y−1)/3 when integral in Z₃. Use normalized Haar probability π.

Hold the entire parity sequence of a positive integer x fixed.
For D≥1 and Haar η consider

    R_D(η) = sup over t≥0 of G(y_t + g_t 3^D η)/g_t.

This changes the source from x to x+3^D η in Z₃. The terms
increase weakly in t by retracing a forward step.

If x is eventually periodic then R_D is everywhere infinite.
Indeed g_t decays along full laps since the additive correction
on each lap is positive. Otherwise the orbit escapes. In this case
put H=R_D(0). We prove H finite and

    π(R_D>B) ≤ M_D/B²                         (B≥H),
    lim as B→∞ of B² π(R_D>B) = κ M_D,
    ∑_{D≥1} M_D ≤ (π_real²/8) h(x)²,                            (1)

where π_real is the circle constant, h(x)=lim y_t/g_t and κ is
the scalar tail constant from equation (3) of
[The first ordinary Collatz value above a height](https://rstation.ai/r/collatz/posts/128).
Only the limit uses that manuscript's scalar asymptotic.
Below we identify M_D both by counting integers and by a limit
of finite ternary cylinder weights.

In particular, at a diagonal point of the initial test E of PR 214,
the ternary section has **density one with summable deficits**.
Indeed H=1 there, and an equal-gain rival necessarily has exactly
a_t odd steps and length t by unique factorization. Its legality
and the additive difference of the sources are unchanged throughout
the section. Thus the deficit at depth D is exactly π(R_D>1).
This is pointwise even though the integer diagonal is Haar null.

## 1. Cutting the inverse tree

On a nonrepeating orbit h(x) exists and is finite. For clarity,
the elementary distinct-visit bound in
[logarithmic digits](logarithmic-digits.md) gives O(Y^0.95)
states up to Y. Hence ∑ 1/y_t converges by dyadic summation,
and y_t/g_t increases by multiplicative factors at most
1+1/(3y_t). Apply this also to any W meeting x. If T^j W=y_t
with b odd steps from W, then

    h(x)/h(W) = 3^(b−a_t) / 2^(j−t).

All legal inverses at a positive integer stay positive integers.
Thus H≤h(x) since h(W)≥W. Both differences in the display are
intrinsic to W by unique factorization.

Let A_D consist of the **odd** positive W meeting x with b−a_t=D.
Write e_W=j−t and p_W=h(x)/h(W). Set M_D=∑ over A_D of p_W².
Disjointness across D and comparison with the sum of inverse
squares over odd integers prove the summability in (1).

At a given t every path of at most a_t+D odd letters has identical
legality at both roots, since a word with b odds imposes one
residue modulo 3^b (clear the denominators and reduce successively).
Its normalized gain is thus ≤H. Cut a longer path immediately
after odd letter a_t+D. At the integer root this produces an odd
W in A_D, and at the perturbed root it produces W+2^e_W η.
Conversely every W in A_D gives precisely such a cut because W
is odd. Consequently for B≥H,

    {R_D>B} = union over A_D of {p_W G(W+2^e_W η)>B}.             (2)

The perturbations share a single η. Each marginal is Haar, even
for negative e_W. At a first strict crossing of L≥1, the cylinder
mass 3^(−b) is at most L^(−2) times the word probability 3^b/4^j
under independent letters with odd probability 3/4. First crossings
are prefix-free. This proves the upper bound in (1).

## 2. Simultaneous high gains at affine roots

For distinct pairs (W_i,e_i), i=1,2, with W_i odd integers and
e_i integers, and fixed positive c_i, we claim

    π(G(W_i+2^e_i η)>c_i B for both i) = o(B^(−2)).             (3)

The odd restriction matters. At roots U and 2U the former can
reach the latter in one reverse step, so simultaneous extremes
can have the full scalar order.

Put n=floor(log B) with natural log. Any crossing needs more than
n−e_i steps for large B since each multiplier is ≤3/2. For each
arm keep the first n−e_i reverse letters. We may discard any event
on either prefix of tilted probability o(1), at Haar cost o(B^(−2))
by the first-crossing bound above.

For a reverse prefix of length j with b odd letters let z be the
formal real endpoint from W_i ignoring legality. The actual
ternary endpoint is

    z + 2^(j+e_i) η / 3^b,             z in 3^(−b) Z.

With tilted probability tending to one all such z through our
cut have magnitude ≤n^C for a fixed C. Indeed the recursion
multiplies by A=2 or 2/3 and adds 0 or −1/3. Since E log A<0,
some 0<q<1 has E A^q<1. Subadditivity bounds E|z|^q uniformly,
then use a union bound. Also the total odd count of each retained
prefix differs from 3n/4 by at most n^(3/5) except at vanishing
cost.

Orient the arms by smaller total count first. At the cuts let
h=b₂−b₁≥0. Write U,V for their respective endpoints. Then

    U=3^h V+Δ,       Δ integral,       |Δ|≤(1+3^h)n^C.

Indeed η cancels and the difference belongs to both Z[1/3] and
Z₃. There are exp(O(n^(3/5))) choices for h and Δ. We bound
the probability on the first arm alone for each choice.

Read both prefixes forward from the cuts for m=min(n−e₁,n−e₂)
steps. The first arm has independent tilted bits in this order.
For a fixed h,Δ reuse U for a binary integer (in Z₂) with those
initial parity bits, extending them independently forever.
The parity bijection follows by iterating the two inverse branches
in Z₂, each of which fixes one low bit and scales by twice a unit.
The second arm is forced by V=3^(−h)(U−Δ). This indeed recovers
the required bits for compatible words. The real rational endpoints
z₁,z₂ satisfy the same relation and have the indicated parity
itineraries in Z₂. Changing z₁ by a multiple of 2^(n−e₁) preserves
at least m bits on both arms.

At forward step s the residual odd-count difference d (second
minus first among remaining letters) gives slope 3^(−d) of V_s
as a function of U_s, with intercept known from the past. Thus
whether parities differ is predictable. At a difference, d rises
with probability 3/4 and falls with probability 1/4. At time m
it must be bounded by |e₁−e₂|. Having at least n^(4/5) differences
therefore costs exp(−Ω(n^(4/5))) by the biased walk bound summed
over move counts, starting at h≥0. Equivalently, generate bits
from separate independent streams for matches and differences,
selecting the stream before seeing the bit.

For fewer differences prescribe their positions, at cost
exp(O(n^(4/5) log n)) possibilities. At the start of a matching
run of length L, equality of parity strings requires U_s and V_s
congruent modulo 2^L. For d nonzero this fixes U_s modulo at
least 2^(max(0,L−O(log n))), since v₂(3^|d|−1)=O(log n)
by factoring successive differences of squares. Conditional
on the past this costs at most (3/4)^max(0,L−O(log n)).

For d=0 the difference is a nonzero integer of size ≤2n^C.
Indeed the remaining inverse prefixes have equal odd counts
and equal length after adding their respective e_i, so the same
cancellation and integrality argument applies, with the retained
bounds on z. If the difference vanished, the two rational states
would have identical forward bits for their common duration.
Any excess steps would all be even, forcing the shorter arm's
odd root to be divisible by two. With no excess the pairs coincide.
Thus such runs have length O(log n). This last restriction is
used only as a necessary condition on compatible pairs. At each
run start d is known, so a long run can be charged the nonzero-d
bound without conditioning on future typicality.

Multiplying conditional bounds for the prescribed runs costs
at most (3/4)^(m−O(n^(4/5) log n)). Both estimates survive the
union over h,Δ and orientations. This proves (3), adapting the
predictable mixed steps of [PR 213 §4](https://github.com/AnarchoSystems/Collatz/pull/213)
to positive log drift in reverse time.

Now apply (3) and the scalar limit to finite subunions in (2).
The omitted events cost at most B^(−2) times the omitted square
sum, proving the exact limit in (1).

## 3. A finite cylinder criterion

Let μ be the distribution in Z₃ of the root prescribed by infinite
independent reverse letters of odd probability 3/4. The nested
legality cylinders shrink to one point almost surely. For any
positive integer x define

    Q(t,D) = 3^(a_t+D) μ(y_t mod 3^(a_t+D)) / g_t².

At the cut in §1 each stopping word contributes precisely its
squared normalized gain to Q by its tilted probability. At fixed
t a given odd W occurs only once, since its forward path to y_t
is deterministic up to the specified odd count (the last reverse
letter is odd, and two different meeting times from W with the
same odd count would require a positive all-even cycle).
Retracing an additional step embeds every old word at the next
date. Thus Q increases weakly to M_D for escaping x, giving a
finite-cylinder expression for the coefficient.

The periodic case illustrates why one must distinguish
the **tail** from a fixed threshold. Repeating laps backwards
costs a contracting gain. No growth of Q is asserted here for
periodic orbits. The empty path already forces R_D infinite
as t grows, regardless of the tails at individual finite times.

## Scope and next question

At an escaping x, Q(t,D) is summable in D uniformly in the
observation time, even with the supremum taken separately for
each D. Could one force a failure of this estimate from binary
data at a positive integer with all g_t>1? A typical-root
estimate cannot answer that question. In particular the tilted
law weights words very differently from counting starts.

Neither (3) nor the summability argument singles out +1. For
the mirror with odd rule (3x−1)/2 the same separation proof
works with the opposite intercept. Positive legal ancestors
stay positive and on an escaping orbit the product correction
is bounded below uniformly over that component by the uniform
reciprocal sum bound on distinct paths in logarithmic digits
(which covers any fixed odd intercept), since log(1−1/(3y))
is bounded below by −1/y. Thus summability survives up to a
constant factor. The mirror has the
cycle 5,7,10 with gain 9/8. The argument excluding cycles by
gain decay genuinely uses the positive sign. For +5 even the
positivity of inverse lifts can fail at Y=1. These estimates
neither exclude positive escape nor settle nontrivial cycles.
