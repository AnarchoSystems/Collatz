# Five aligned parity blocks over two words

[FiveBlocks.lean](../optional/sieve/Sieve/FiveBlocks.lean) works in
Std. Let T be the shortcut map with odd branch (3x+1)/2.
Read parity before each step. Fix a start x and cut the first 5n
bits into five consecutive blocks of length n beginning at time zero.

## Checked results

Suppose these blocks are drawn from two binary words U,V with the
same number of ones. They may coincide. If

    2(x+1) 27^n < 32^n,                                               (1)

then two of the five states X_i = T^(in)(x), 0≤i≤4, are equal.
This is `collision`. The hypothesis `Tiled` uses the actual parity
traces, including the trace from X₄ to X₅. There is no assumption
on the order of the blocks or on later bits. By `scale`, x+1≤2^k
and n≥5(k+2) suffice for (1).

* **Escape.** By `escape` a nonrepeating orbit cannot start this
  way under (1). By `unbounded`, having such blocks at unbounded
  lengths from the same start forces a repetition. The two words
  may change with the length. At a later cut use the state there
  as x and check the height inequality again.
* **Cycles.** By `cycle`, any distinct prefix of length t has
  t≤4n under the hypotheses. In particular a simple lap has period
  at most 4n. This leaves shorter cycles and other block patterns open.

### The case where no adjacent pair repeats

Put D=2^n, A=3^a for the common odd count a. The
[trace equation](Normalized.lean) gives

    D X_(i+1) = A X_i + C_i,

where C_i depends only on the chosen word. Since T(y)+1 ≤
3(y+1)/2, (1) gives 2 X_i < D² for i≤3. Two successive
corrections determine X_i modulo D² by composition and
coprimality. Thus a repeated pair of words already gives equality
of the corresponding starts.

If the four pairs differ, the five labels are 00110, 01100,
10011 or 11001. In all four cases

    C₀+C₂ = C₁+C₃ = C₂+C₄.

Consequently the two sums X₀+X₂ and X₁+X₃ have the same two
successive corrections under the recurrence for sums. They are
both below D², so they are equal. Their successors X₁+X₃ and
X₂+X₄ are also equal. Hence X₀=X₄. This is the extra step
beyond counting repeated parity words. The Lean proof
`repeat_of_two` only uses the two possible corrections, the
common multiplier, coprimality and the size bounds.

## Substitutions and shifts on paper

Let σ replace each of two letters by a word of the same length
L≥2 and same weight a. The two images under σ^m have length
n=L^m and weight a L^(m−1) for m≥1. Any infinite fixed point w
therefore supplies the aligned five blocks at arbitrarily large
scales. A repeated state forces eventual periodicity of the entire
parity tail by determinism. Thus if w is not ultimately periodic,
it cannot be the itinerary of an ordinary integer orbit. Passing
from substitution words to the checked hypothesis is informal.

**Deleting a fixed prefix.** It is insufficient merely to wait
until the next boundary, since its height might be too large.
Suppose the itinerary from y equals w with s initial bits deleted.
Prepend the missing bits in reverse order starting at y. For a
zero replace z by 2z and for a one replace it by (2z−1)/3.
These rational predecessors have odd denominators and exactly the
required parities. After clearing all denominators by q=3^s the
resulting sequence Y has signed integer states and step rule
Y/2 or (3Y+q)/2 according to parity. It starts at a fixed Y₀
and equals q times the given trajectory from time s onward.

The same affine equations hold with corrections multiplied by q.
For either step, |Y'|+q ≤ 3(|Y|+q)/2. Choose n=L^m large enough
that 4(|Y₀|+q)27^n < 32^n. The first four boundary states then
have absolute value less than D²/4. Differences of two states,
or of two sums of two states, have absolute value below D².
Thus congruence again gives equality in both cases of the proof.
Determinism forces eventual periodicity, contradicting the choice
of w. This signed extension is outside Lean. It also covers a
match beginning at any later state of an ordinary orbit.

**Example and comparison.** M. Sharpe's
[Rung One manuscript](https://github.com/msharpe248/collatz/blob/main/paper/rung1.tex)
treats 1→110, 0→011 and all shifts by a Mahler-method argument.
We read the manuscript and have not replayed its external Lean
development. Its irrationality statement for a series is a
different conclusion. For this example the fixed word starting
at 1 satisfies w_(3i)=w_i and w_(3i+2)=1−w_i. A least eventual
period divisible by 3 would give a smaller one by the first
identity. A period coprime to 3 would make w constant on its
tail because w_(3i+1)=1 for every i, contradicting the second
identity. Thus the example satisfies the aperiodicity hypothesis.

The finite argument has no odd-density premise and uses neither
the broader claim of [López and Stoll, Theorem 1](https://arxiv.org/pdf/2101.12747)
nor an assumption that all automatic itineraries are excluded.
See the [repository discussion](Envelope.md#literature-boundary)
of the inference after their equations (15) and (16). Here the
two equal-weight words are a substantive restriction.

## Controls on paper

For b=−1 or 5 in (3x+b)/2 the corrections are multiplied by b.
The signed proof applies with q replaced by |b| in the size
estimate. For positive trajectories 2(x+|b|)27^n < 32^n already
suffices. The ordinary lap 1,2, mirror lap 5,7,10 and +5 lap
23,37,58,29,46 each give a single repeated block when n is a
sufficiently large multiple of the corresponding period. They
meet the adjusted height test and repeat already at X₁.
The argument gives no separation by sign. It also does not
exclude an escaping orbit using three different words among
the five blocks or unequal weights.
