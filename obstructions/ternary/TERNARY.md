# Unequal competitor experiment

[Competitors.lean](Competitors.lean) checks that if x+5=2^t k with
k≥22, every z<x meeting the orbit at time t needs both more than t
steps and more odd steps than the original segment. For 3 | x it
needs at least two extra steps. [Ternary.lean](Ternary.lean) proves a stronger result. Keep x ≡ −5 mod 2^t, take t a multiple of three, and impose
3^D | x simultaneously. Every smaller competitor requires more than D
extra odd steps. The precise statement is `Maximal.arbitrary_budget`.
For every n,D the start can be chosen with

    22 · 2^(3n) · 3^D ≤ x+5 < 23 · 2^(3n) · 3^D.

For any i ≤ 3n, any z < x and **any** time s, if T^s z = T^i x then
odds(z,s) > odds(x,i) + D. In particular choosing z=T^i x and s=0
shows that no observed point is below x.

* Let a=2t/3 and y=T^t x, so y+5=3^a k. Suppose z<x reaches y with
  a+d odds where 1≤d≤D. Split just after d odds, at time j. The suffix
  uses a odds. By the mirror partner argument its length must be t+r
  with r≥0, and the intermediate state is 2^r(x+5)−u, where u reaches
  mirror 5 with a odds in t+r steps.
* Each pair of mirror odd steps from ancestors of 5 has product of
  factors (3−1/z) at least (14/5)(20/7)=8. Odd states are ≥5, and
  after 5 comes 7. Hence 5≤u≤5·2^r. Put v=5·2^r−u.
* The first j steps reach 2^r x+v. Since 3^d divides x, the same word
  is ternary-compatible with v. For v>0 it lifts to a positive start
  w reaching v in j steps, by Maximal.lift. For v=0 the endpoint
  2^r x would be divisible by 3. This is impossible after an odd step.
* Subtract identities to get z = w + 2^(r+j)(x/3^d). Thus z<x forces
  2^(r+j)<3^d, so v>2^r w. But v≤5(2^r−1) forces w<5. If r=1,
  w≤2 has orbit bounded by 2. If r≥2, w≤2 again fails, and w=3,4
  have orbits bounded by 8. This precludes the competitor.
* For any earlier t'≤t append the common forward tail to both paths,
  preserving the odd count difference. The two congruences on x are
  compatible for arbitrary finite t,D, but not simultaneously for all
  t,D on any one positive integer. No counterexample follows.

## What happens above D?

[Excess.lean](Excess.lean) treats an extra allowance H. If a smaller
start meets the last endpoint using at most 2n+D+H odd steps, with D>0,
`seed_from_meeting` produces a positive ordinary Collatz seed w and time i
with

    2^H w < 5·3^H,    odds(w,i) = D,    2^i < 3^(D+H).

Cut off the last 2n odd steps as above. Write the remaining count as
D+h, with 0<h≤H. Peel only the last D odds of this remaining segment.
The state before those D odds is 2^(i+r)(x/3^D)+w. Each of the first h
odd steps multiplies the state plus one by 3/2, and even steps cannot
increase it. This gives 2^(i+r+h)<3^(D+h). The peeled word carries w
to v≤5·2^r, giving the seed bound.

* **Finite consequence.** `extra23` excludes every competitor with ≤D+23
  extra odd steps at every endpoint through time 3n when D≥12440.
  `halves16` checks that every integer from 2 through 65535 reaches
  at most half its value within 154 steps. Hence w reaches 1 by time
  16·154. The 1,2 tail violates the time bound above by `late_seed`.
* **Escape.** `Frequent H` asks for such meetings for unbounded D at
  fixed H. All other data may vary. By `escape_from_shortcuts` this
  would give a single escaping w in the displayed range, refuting
  Collatz. Indeed every bounded seed has a finite cutoff by `gain`
  and `bounded_seed`. Each odd step contributes a positive correction.
* **Cycles.** Even an unknown nontrivial ordinary cycle would have a
  finite cutoff. The escape implication cannot exclude such cycles.
  The mirror supplies the cycle through 5 in the construction. Changing
  the sign in the seed dynamics reverses the correction in `gain`.

The converse is open. An escape would still need to supply a complementary
mirror path. The endpoint v after i steps must be 5·2^r−u where u reaches
mirror 5 in 3n+r steps with exactly 2n odd steps. The small seed bounds
alone discard that constraint. Focus on the possible u before increasing
the numerical constants.

## Successful thresholds have upper Banach density zero

**Status.** The integer input below is checked by
[partner_from_meeting](Excess.lean) and [trim5](Partners.lean).
The counting argument is a mathematical proof on paper, outside Lean.

Call D>0 successful if the meeting in `Frequent H` exists for that D.
For every interval of N consecutive positive integers, uniformly in its
location and H≥0, the number of successful D is

    O( N (3/2)^H (1+H) / log N ).

Here N is sufficiently large, and all constants are absolute. In
particular the proportion tends to zero even with H=floor(log₂(log N)).
The statement allows independent choices of x,n,k,z,s for every D.
Success at any earlier endpoint also gives success at the final endpoint
by following the common tail. This restriction holds even if Collatz
has an escaping orbit.

### Integer input

For each success choose the seed w, time i, slack r, excess h≤H and
mirror ancestor u given by `partner_from_meeting`. Write v=T^i(w).
Trim complete laps after the first visit to mirror 5. For some m≥0,

    M^(3m+r)(u) = 5,     mirror odd count = 2m,
    v + u = 5·2^r,       u/2^r ≤ 5(49/50)^m,
    odds(w,i) = D,       2^(i+r+h) < 3^(D+h).

Indeed before the first visit each odd mirror input is ≥7, so its
undivided factor is ≥20/7. Each pair saves a factor 8/(20/7)^2.
As v>0 we have m≥1 (a purely even path would give u=5·2^r).
Thus y=v/2^r lies in [1/10,5]. The normalized value

    A = 2^i v / 3^D

lies between w and 5(3/2)^H. For fixed w it increases weakly with D
among successful observations. More odds require a later time and each
ordinary step preserves or increases the normalized value. On the circle,

    D log₂ 3 = log₂ y − log₂ A     (mod 1).

### Close pairs cost a definite amount

Fix w. Choose one observation for each successful D using this seed.
Write a(D)=log₂ A and B=log₂ 5 + H log₂(3/2). The a(D) are
nondecreasing in [0,B]. Take an integer gap cutoff L≥1 and M=100L.

1. **Small m.** The checked lemma `revisit` gives

       T^(i+r)(w) ≤ 5·9^m,     odds(w,i+r) ≤ D+2m.

   Indeed u and v have matching parities for r steps since their sum
   starts divisible by 2^r. After those steps their sum is 5 times
   3 raised to the shared odd count, which is at most 2m. If m≤M,
   the next odd input is at most 5·9^M. Its contribution to log₂ A
   is at least log₂(1+1/(15·9^M)), hence at least 1/(30·9^M).
   This increase is included by any observation at D'≥D+2M+1.
   In each residue class modulo 2M+1 the successive increases are
   disjoint. Allowing one last observation per class, at most
   (2M+1)(1+30 B·9^M) thresholds have m≤M over the entire half-line.

2. **Large m.** For m>M, the distance of log₂ y from log₂ 5 is
   at most 2(49/50)^M, by the logarithm bound for relative errors
   below 1/2. For 1≤d≤L the distance of d log₂ 3 to the nearest
   integer is at least 1/(2·3^L). Indeed 3^d and the nearest power
   of two on the log scale differ by at least one, and their maximum
   is at most 2·3^d. For L≥3 we have
   2(49/50)^(100L) ≤ 1/(4·3^L), since (49/50)^100 < 1/7.
   Thus two large-m observations at distance d≤L require an increase
   of at least 1/(4·3^L) in a(D), by the circle identity. Among the
   ordered large-m observations at most 4 B·3^L consecutive gaps
   can be this short, globally.

Consequently any interval of N consecutive integers contains at most

    (2M+1)(1+30 B·9^M) + 1 + 4 B·3^L + N/L

successes for this seed. Set L=floor((ln N)/500) for large N. Since
100 ln 9 < 250, the first term is O((1+H)√N log N). Sum over the at
most 5(3/2)^H seeds. This proves the claimed bound with absolute
constants. In particular for each fixed gap cutoff only finitely many
pairs for a fixed seed are that close. The finite union over seeds
need not have gaps tending to infinity, but eventually every interval
of any fixed length has at most one observation per seed.

### What better Diophantine estimates would buy

Assume a lower bound dist(d log₂ 3, ℤ) ≥ c d^(−K) for d≥1 with
fixed c,K>0. Replace M by ceil(log(8L^K/c)/log(50/49)), for large L.
The same proof costs O((1+H) log L · L^(K ln 9/ln(50/49))) small-m
observations and O((1+H)L^K) short large-m gaps per seed. Taking
L=floor(N^δ) for sufficiently small fixed δ>0 gives a power saving.
Even that allows infinitely many isolated successes. No existence of
a shortcut follows from the estimate. A missing ingredient is a way
to turn one escape into a cluster of meetings for the same seed.

## Fixed windows checked in Lean

[Spacing.lean](Spacing.lean) proves the qualitative fixed-window
conclusion independently of the quantitative counting argument.
`Maximal.window` takes arbitrary fixed H and L. Beyond some B every
[N,N+L] contains at most floor((5·3^H−1)/2^H) distinct successful D.
Partition into long fixed windows to recover upper Banach density zero
for fixed H on paper. The quantitative rate above remains informal.

The key is `tight_gap`. With A=3^L, call x tight if x+u=5·2^r and
(A+1)(u+A)<5·2^r for some natural u,r. Two tight states on the same
orbit cannot be separated by d odd steps with 1≤d≤L. For t total
steps, `affine_error` bounds 2^t T^t(x) between 3^d x and 3^d x+2^t 3^d.
Replacing the endpoints by the two nearby dyadic multiples would now
violate `dyadic_gap`, since 2^(t+s) and 3^d·2^r differ by at least 2^r.

On an escape, `revisit` forces m to tend to infinity as D increases.
Thus every late observation is tight at any fixed precision. On a
bounded orbit `bounded_seed` disposes of successes regardless of m.
The mirror supplies the factor 49/50. Positivity of the ordinary
correction enters both the affine lower bound and the bounded seed
argument. The proof gives no rule forcing any mirror return.

## Fixed precision does not force the meeting

[Dyadic.lean](../../Collatz/Dyadic.lean) gives a positive result about *every*
hypothetical escaping orbit w. For each fixed A, `Maximal.syndetic`
supplies W independent of w. For all sufficiently large D, some
E in [D,D+W] is the odd count at a tight state of w. Increasing A
makes the relative deficit below 5·2^r arbitrarily small. The clock
counts odd inputs. No bound on the number of even steps is required.

To see the mechanism, set B=6(A+1). The near-powers lemma gives
3^j/2^e slightly below 1. Multiply repeatedly by this ratio until
crossing a dyadic threshold scaled by B/(B+1). This gives an odd
count increment d≤W and a dyadic multiple R of 5 with

    (B+1)3^d x ≤ B R ≤ (B+3)3^d x.

Take the actual segment with d odd inputs starting from x. Its final
value exceeds the multiplicative prediction by at most 3^d. Escape
makes this additive error small compared with the final value
uniformly for d≤W. The deliberate downward offset leaves enough room
to stay below the target, as proved in `approach`.

Now fix **both** A and H. In each sufficiently late block of
(seeds H + 1)(W + 1) consecutive odd counts there are more distinct
tight observations than possible successful thresholds. Thus at least
one tight observation has no successful meeting for **any** permitted
choice of x,k,n,z,s. This is [`Maximal.missed`](Approach.lean). The quantifiers matter.
The result is conditional on escape, and does not exclude isolated
exact meetings. It prevents using fixed relative precision as a
sufficient local test for such meetings on an escape without a new
argument. The approach theorem requires divergence to infinity.
Neither the cycle at 1 nor the mirror cycles at 5 and 17 satisfy that
premise. Bounded trajectories are covered separately by `bounded_seed`.
