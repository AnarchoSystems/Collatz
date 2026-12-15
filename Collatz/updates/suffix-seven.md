# A suffix bound for minimum odd ancestors

Which expanding starts resist comparison with smaller seeds at a common
endpoint? For the odd map $U(x)=(3x+1)/2^{v_2(3x+1)}$, consider a path
from $x$ of length $r$ with exponents $a_i$ in $\{1,2\}$. Define

$$
 R_r=1,\qquad R_i=(1+2^{a_i}R_{i+1})/3 \quad (0\le i<r).
$$

**Theorem.** If every $R_i<7$, then any positive odd $z$ with
$U^r(z)=U^r(x)$ either equals $x$ or is at least $2x+1$. Its total
number of divisions by two is at least that of $x$, strictly greater
if $z\ne x$. This holds on every contiguous subword. Replacing 7 by
7.001 is false even with strict expansion of all forward prefixes.

[Seven.lean](../Seven.lean) proves the comparison and gap for paired
paths and checks the numerical failure. The extensions below are paper
arguments. The comparison builds on the reverse affine relation in
[rStation 1, Lemma 1 and Theorems 2 and 6](https://rstation.ai/problems/collatz/papers/1).
The suffix bound replaces a prohibition on consecutive twos and needs
no periodic itinerary or negative basin enumeration.

* Every finite word without consecutive twos passes. Backwards, a 1
  gives a value below 5 and a 2 then gives a value below 7.
* Arbitrarily many double twos are possible. For the periodic repetition
  of 11122, the periodic solution starting at the first 2 has value
  $493/115$ there, its maximum. The other phases lie between 1 and this
  value by the recurrence. Every finite factor passes by monotonicity.
* The same monotonicity proves heredity since all suffix values are
  at least 1 and truncation replaces one of them by 1. In fact a
  finite suffix value cannot equal 7. Its reduced denominator is odd.
  From 7 the next value would be 10 or 5, and 10 is impossible because
  all numerators are odd. From 5 only 7 is possible by the odd
  denominator condition. This loop cannot end at 1.

## Comparison

At a cut let $X,Z$ denote the two odd states. For the suffix let $p$
be the ratio of alternative to original products of divisors. We prove
backwards that $p$ is an integral power of two with $p\ge1$ and
$$
 Z=pX+c,\quad 0\le c,\quad c+1\le pR,\quad
 p=1\Rightarrow c=0,\quad (p,c)\ne(2,3).
$$
The endpoint has $(p,c)=(1,0)$. Prepend divisors $A=2$ or $4$ and
$B=2^b$, $b\ge1$, respectively. The new ratio and offset satisfy

$$
 q=Bp/A,\qquad 3d+1=q+Bc.
$$

Only $p=1,A=4,B=2$ could give a fractional ratio. Then $Z=X$ and
$4X$ and $2X$ would both be 1 modulo 3. Thus $q$ is integral and the
offset $d$ between the new states is a nonnegative integer. Moreover
$3(d+1)=q+Bc+2\le q+BpR=3qR_{\rm new}$.
Offsets are even for ratio one and odd otherwise.

If $q=1$, the cap leaves $d=0,2,4$. For $d=4$ we need $Bc=12$
and $Bp=A\le4$. With $B=4$ this contradicts $p=1\Rightarrow c=0$.
With $B=2$ it requires $c=6$, excluded by parity or the same implication.
For $d=2$, $Bc=6$ forces $B=2,c=3$, hence $p=2$, also excluded.
Finally $(q,d)=(2,3)$ would require $Bc=8$ and $Bp\le8$.
For $B=2,4$ the positive even offset is impossible, and for $B=8$
we have $p=1,c=1$. This closes the induction. In Lean, Pair uses
a common denominator $v$ for the potentials (one may take $3^r$)
and records the products of divisors directly.

## Additional depths on paper

If $3^k\mid x$, no smaller odd seed reaches the endpoint at depths
$r$ through $r+k$. Indeed suppose $z<x$ does so at depth $r+j$,
$1\le j\le k$. Then $U^j(z)=px+c$ by comparison. Here $c\ne0$
since an odd image cannot be divisible by 3. Hence $p\ge2$ and
$c<7p$. Let $B$ be the product of divisors in the first $j$ steps
from $z$. Subtracting the homogeneous part gives
$$
 w=z-Bp(x/3^j),\qquad U^j(w)=c .
$$
At each earlier cut the subtracted quantity is the remaining product
of divisors times $px$ divided by 3 to the remaining odd depth. It
is an even integer, so all exact valuations persist. A negative odd
start stays negative, hence $w>0$. Now $Bp<3^j$ since $z<x$, and
$c>3^j w/B>pw$. Thus $w$ is 1, 3 or 5. Their positive-depth odd
images (1 alone, or 5 then 1) never exceed $2w$. Contradiction.

At depths $s<r$ the suffix comparison gives a lower bound $U^{r-s}(x)$.
So when all forward prefixes stay above the start, every smaller
source needs at least $r+k+1$ odd steps.

## Near-boundary failure

The theorem witness in Seven.lean checks both exact exponent lists,
strict prefix expansion on both paths, and the original suffix cap
7.001 by integer arithmetic. The data are

* $x=3096721702275849946646183931$,
* $z=(x+3)/2=1548360851137924973323091967$,
* $U^{69}(x)=U^{69}(z)=130451525156234396606244432893459$,
* division totals 94 and 93, respectively.

The maximum original potential computed as a rational is
$45234001879424957994595919/6461081889226673298932241$.
The search worked backwards from $(1,0)$, keeping the least potential
found at each ratio and offset, with ratios through $2^{11}$.
Reaching $(1,6)$ allows prepending exponents 121 versus 111 to give
the smaller source. No optimality claim about the example's length.
The same paths lift on adding $2^{95}t$ and $2^{94}t$ to the respective
starts for any nonnegative integer $t$, since the endpoint shifts by
$2\cdot3^{69}t$ in both cases.

## Scope and controls

For odd translations $b=-1,5$ the affine comparison reads $Z=pX+bc$.
The same arithmetic carries through for the normalized offset, since
$b$ is odd and prime to 3 (integrality follows from the recurrence
modulo 3). The mirror reverses the sign of the physical offset, so
the positive gap does not follow from the same inequality. Scaling
the failure pair by five transfers it to the +5 map. The additional
depth argument uses the specific small ordinary odd trajectories.

An infinite passing path would escape exponentially. Indeed the
product of the forward multipliers is
$R_r/R_0$ times the product of $(1-1/(3R_i))^{-1}$ over $i<r$,
hence at least $(21/20)^r/7$. Thus a cycle cannot pass on arbitrarily
many laps. For escape, the unresolved question is whether any positive
integer realizes an infinite passing word. Failure of the bound alone
does not supply a smaller ancestor.
