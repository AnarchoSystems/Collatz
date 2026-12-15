# How far away is the largest synchronous companion?

For the shortcut map $T$, put $A_j(x)=\mathrm{odds}(x,j)$,
$\lambda=\log_2 3$, $d_j=j-\lambda A_j$, and
$\gamma=1-\lambda/2=0.207518\ldots$. All logs below are binary.
Two seeds are companions at time $m$ if they have the same
$Y=(T^m x,A_m(x))$. Let $R$ be the largest nonnegative displacement
to a companion on the right, allowing **all** positive integers and including
the seed itself. Let $F$ count companions inside the sampling set.

**Uniform interval theorem (paper proof, self-contained).** For $X$ uniform
on any $2^m$ consecutive positive integers, for every fixed $B>0$, outside
probability $O_B(m^{-B})$,
$$
 \log F = d_m+O_B(\log m),\qquad
 \log(1+R)=d_m+O_B(\log m).
$$
The lower bound on distance already holds inside the interval. Thus both
logs, centered at $\gamma m$ and divided by $\lambda\sqrt m/2$, converge
jointly in law to $(Z,Z)$ for a standard normal $Z$. In particular fluctuations
of order $\sqrt m$ survive even after taking a logarithm. The offset can
grow arbitrarily fast.

[Finite Lean estimates](../SparseCube.lean) prove the envelope, separation
and width below. The counting, probability and limit arguments are on paper.

## Two finite bounds

Write $M_j=2^{-d_j}$. If $d_j\le r$ for every $j<s$, then
$$
 M_s x\le T^s x\le M_s(x+s2^r).
$$
Indeed, dividing the state by its multiplier, each odd step at $j$ adds
$1/(3M_j)$ and an even step adds zero. Thus a right companion at time $s$
has displacement at most $s2^r$, with **no** prefix condition on the
companion. This proves finiteness of $R$.

At first crossing $s$ of a positive integer level $r$ by $d$, the multiplier
is at most $2^{-r}$. On an interval of diameter $D2^r$, seeds crossing at
the same $s$ with the same $A_s$ therefore have endpoints at time $s$
of diameter at most $D+s$. There are at most
$P=(m+1)^2(D+m+1)$ labels $(s,A_s,T^s x)$ among seeds crossing by $m$
in that interval, for integer $D\ge1$. Each label determines $Y$.
This also works if only a few scattered seeds in the interval cross.

## Proof for uniform intervals

The first $m$ parity bits are independent fair bits. Indeed seeds differing
by $2^j$ times an odd number first differ in parity at time $j$, since
each matched step lowers the 2-adic valuation of their difference by one.
This gives a bijection on residues. Consequently $A_m$ is binomial and
$d_m$ has positive drift. With failure $O_B(m^{-B})$,
$$
 d_m\ge\gamma m/2,\qquad \max_{j\le m} d_j\le d_m+C_B\log m .
$$
For the second bound choose $t>0$ small enough that
$q=\mathbb E 2^{-t d_1}<1$ by positive drift. The union bound on suffixes
costs at most $m^{-tC_B}\sum_{k\ge0}q^k$. The first bound follows by
Hoeffding. Separation now gives the upper estimate on $R$.

For the lower bounds, at **each** level $1\le r\le m$, partition the
sampling interval into blocks of length $2^r$. In every block discard
the first and last $K_r=\lfloor 2^r/m^{B+6}\rfloor$ seeds of each
crossing label in numerical order (all of a short list if necessary).
The total discarded probability over all levels is at most
$2mP/m^{B+6}$ with $D=1$. At $r=\lfloor d_m\rfloor$ a surviving
typical seed has at least $K_r$ companions on each side inside its block.
In particular its right reach is at least $K_r$.

For the upper bound on $F$, the seed could have atypical companions to
its left. Instead discard the last fraction $m^{-B-1}$ of **each**
$Y$-fibre, rounding down. Else $1+R\ge F/m^{B+1}$. This proves both
estimates. The joint limit follows from the binomial central limit
theorem and the vanishing normalized errors.

## Irregular sparse inputs

Here the external input is [rStation 301 v2, Theorem 8](https://rstation.ai/problems/collatz/papers/301),
used only for the word 1 and exponent parameter zero. The following
extension depends on that preprint. Let
$$
 X=c+\sum_{i\in I} b_i u_i 2^i,
$$
with all outcomes positive, arbitrary integer offset, $I\subset[0,m)$
meeting every run of $g$ places, odd integer $|u_i|\le D$ and independent
bits of biases $p_i\in[\delta,1-\delta]$, for fixed $g,D,\delta>0$
with $g,D$ integers. The least changed place distinguishes outcomes.
The preprint gives exponentially small tails for
$|A_j-j/2|>\eta j$ for fixed $\eta>0$. The finite scheme extends by
adding coins at every place from $m$ onwards, invisible through time $m$
by the residue argument. By a union bound for $j$ above a small fixed
fraction of $m$, and the trivial bound below it, for each fixed small
$\epsilon>0$ except with probability $e^{-\Omega(m)}$,
$$
 d_m\ge(\gamma-\epsilon)m,\qquad
 \max_{j\le m}d_j\le(\gamma+\epsilon)m .
$$

**Sharp reach.** Separation gives the upper exponent $\gamma+\epsilon$
up to a polynomial factor. Set $r=\lfloor(\gamma-\epsilon)m\rfloor$
and $l=\lfloor(\gamma-2\epsilon)m\rfloor$ with $2\epsilon<\gamma$.
Freeze all coins outside $[l,r)$. The diameter is at most $D2^r$.
Within each such slice, delete the first and last $K$ seeds per crossing
label. The unconditional cost is at most
$$
 2KP(1-\delta)^{\lfloor(r-l)/g\rfloor}.
$$
This counts atoms before conditioning on crossing. Even for $K=2^{\alpha m}$
rounded down with sufficiently small $\alpha>0$ the cost is exponentially
small. Each surviving crossing seed has at least $K$ companions on
**each** side, all at distances at least $2^l$ by divisibility. The same
argument allows fixing the total number of ones by adding it to the label,
at cost a factor $m+1$. Thus $\log(1+R)/m$ concentrates exponentially
at $\gamma$ even for very sparse inputs.

**Endpoint entropy.** Writing $H$ for Shannon entropy in bits and $h$
for binary entropy, uniformly for these schemes,
$$
 H(T^m X)=\sum_{i\in I,\ i\ge\gamma m} h(p_i)+o(m).
$$
Indeed, given all bits from $r$ upward, crossing seeds have at most $P$
possible labels. Encoding a crossing flag and, on failure, all bits,
gives the upper bound with cutoff $r$ and overhead $O(\log m)+o(1)$.
Conversely set $b=\lceil(\gamma+\epsilon)m\rceil$. Given $Y$, all
seeds satisfying the prefix bound have diameter at most $m2^b$ by
separation applied to the least one. Their sums over indices at least
$b$ differ from $X-c$ by at most $D2^b$, and are distinct multiples of
$2^b$ for distinct high patterns. Thus at most $m+2D+1$ high patterns
are possible. A flag and the same exceptional encoding give
$H((b_i)_{i\ge b}\mid Y)=O(\log m)+o(1)$. The count $A_m$ costs at
most $\log(m+1)$ bits. Moving either cutoff to $\gamma m$ costs at
most $\epsilon m+2$ bits, proving the formula as $\epsilon$ is arbitrary.

**Orbit incidence.** Any one forward orbit as a set has at most $m+1$
distinct preimages per endpoint under $T^m$ within that set. On an
injective trajectory this is immediate. On an eventually periodic one
only the last $m$ transient states can join the cyclic permutation,
and transient endpoints have at most one preimage in the orbit.
Counting at most $m+1$ seeds per crossing label in the frozen slices
therefore bounds the probability of hitting any specified orbit by
$e^{-\Omega(m)}$, uniformly in the orbit. This conclusion concerns
membership as a state, not eventual entry into an orbit.

## Limits and controls

For $3x-1$ the normalized corrections reverse sign, so the unrestricted
bound controls the left reach. The interval proof reflects accordingly.
For $3x+5$ the errors grow by a factor five, leaving the interval
exponents unchanged. Parity bijectivity holds for both. Thus the
estimates coexist with the mirror cycle through 5 and the +5 shortcut
cycle through 1. They exclude neither individual cycles nor escaping
trajectories. A least nonconvergent seed cannot have a smaller positive
companion, since their futures coincide. The unresolved issue is how
to force such a merger or descent for an individual exceptional seed.
For instance $2^m-1$ has only odd moves through time $m$, hence no
positive-level crossing at this horizon.
