# Collisions between surviving words

[Survivors.lean](../../optional/sieve/Sieve/Survivors.lean) is a refinement
of the [ternary maximality test](MAXIMAL.md). Write t for the length of
a shortcut parity word, a for its number of ones, and C for its
[correction](../../Collatz/Family.lean). A trajectory from x to y obeys

    2^t y = 3^a x + C.

A word **survives** here if 3^p > 2^j at every nonempty prefix of
length j with p ones. For positive ordinary starts this forces every
observed value after time zero above the start. In general an additive
correction could also prevent descent when the nominal multiplier is
below one. The definition concerns the multiplier alone.

## Checked results

All declaration names below are in `Collatz.Survivors`.

For fixed t ≥ 2 and a, each residue of C modulo 3^a admits at most
**1 + floor(a/12)** surviving words. The Lean certificate is an
injection into the integers from 0 to floor(a/12).

* `charge` gives 3C ≤ a 3^a. A one at zero-based position j
  with i previous ones contributes 2^j 3^(a−1−i). Survival gives
  2^j ≤ 3^i, with equality at the first one and strict inequality
  for j > 0. The proof uses the weak bound throughout.
* Survival forces initial bits 11. Thus C equals 5·3^(a−2) modulo 4.
  By `spacing`, agreement modulo 3^a therefore implies agreement
  modulo 4·3^a.
* `code_bound` bounds floor(C/(4·3^a)) by floor(a/12).
  In one residue class, equality of these quotients implies equal
  corrections. `code_injective` applies the existing
  [fixed-weight injectivity](../../Collatz/Fiber.lean) result.

At t = 34, a = 22 the bound of two is attained. Bits are listed
in chronological order. Lean's numeric encoding reads the low bit first.

| Start | Word | C |
| ---: | --- | ---: |
| 15231450875 | 1101101110011011010110110110110101 | 162145464701 |
| 15231450879 | 1111111101111011101101011000100100 | 36621226265 |

`certificate` checks both prefix tests, lengths, weights and corrections.
The difference is exactly 4·3^22. For every natural m, add 2^34 m
to both starts. The same words still lead to the same endpoint
27822043514 + 3^22 m (`traces`, `merger`). Thus `exclude` proves
the larger start reaches 1 **assuming every smaller positive integer
reaches 1**. It cannot be the least counterexample.

For any suffix w, `suffix` supplies m so both starts continue with
exactly w. Indeed the common endpoint varies with odd stride 3^22.
One can solve the affine divisibility condition modulo 2^(length w)
for m. The theorem uses `Family.realize` to certify the path.
If w survives, both extended words survive and the correction difference
becomes 4·3^(22+count w) by `extensions`. The two contributions from
the common suffix cancel.

## Counting consequence on paper

Let S(s) count surviving words of length s. Each such suffix gives a
different surviving word of length s+34 starting with the second row.
The first row with that suffix gives a larger correction in the same
ternary class, violating maximality. Truncating any surviving word to
its first s bits gives S(s+34) ≤ 2^34 S(s). Thus at least a fraction
2^−34 of the surviving words at each length ≥ 34 fail maximality.
This is a count of words. The m realizing a suffix can depend on it.
This fixed saving cannot eliminate all candidates for cycles or escape.

## Controls

`controls` checks the mirror starts 1948418309 and 1948418305 reach
3559016095 after 34 steps with 22 odd inputs. These starts are
2^34 minus the two table entries, in order. The mirror subtracts C,
so the word with the **larger** correction now has the **larger**
start. It is the first row that loses the least-start comparison.
For +5, multiplying both original starts by five gives 76157254375
and 76157254395. Both reach 139110217570 at step 34. Scaling preserves
parity and multiplies the displacement by five. Merging itself is
common to all three maps.

## Exhaustive search, computational evidence only

The following Python 3 search found no earlier pair and five at
length 34. Lean certifies the displayed pair and the general lemmas
above. Minimality and the total of five are computational results.

Number the ones from i = 0. Their positions j satisfy j ≥ i and
j ≤ min(t−a+i, floor(log₂ 3^i)) by the available space and the
survival condition immediately before j. Taking all upper bounds gives
an upper bound U on C. Taking all lower bounds gives 3^a−2^a.
By spacing, the larger correction in a collision must be at least
this lower bound plus 4·3^a. The search chooses positions in decreasing
order and discards a branch once its loss from U exceeds the slack.
It decodes each possible smaller correction by reading the first bit
from parity, subtracting its contribution and dividing by two.
Lengths below two have no pair. Through 33 steps the only nonempty
candidate lists, indexed by (t,a), were (32,21), (33,21), (33,22)
and (33,23), with 12, 12, 66 and 1 entries respectively. At 34 the
counts were 362, 162 and 1 for weights 22, 23 and 24. All five
collisions were at weight 22.

```python
def decode(C, t, a):
    p = 0
    for j in range(1, t + 1):
        if C % 2:
            if p == a:
                return False
            p += 1
            C -= 3**(a - p)
        if C < 0 or 3**p <= 2**j:
            return False
        C //= 2
    return p == a and C == 0

def search(t, a):
    K = 3**a
    lo = K - 2**a
    last = [min(t-a+i, (3**i).bit_length()-1) for i in range(a)]
    U = sum(2**j * 3**(a-1-i) for i, j in enumerate(last))
    def visit(i, end, slack):
        if slack < 0:
            return
        if i < 0:
            yield lo + 4*K + slack
            return
        for j in range(min(end-1, last[i]), i-1, -1):
            loss = (2**last[i] - 2**j) * 3**(a-1-i)
            if loss > slack:
                break
            yield from visit(i-1, j, slack-loss)
    for C in visit(a-1, t, U-lo-4*K):
        assert decode(C, t, a)
        yield C, [D for D in range(C-4*K, lo-1, -4*K) if decode(D, t, a)]

for t in range(2, 35):
    for a in range(2, t+1):
        if 3**a <= 2**t:
            continue
        rows = list(search(t, a))
        if rows:
            print(t, a, len(rows), [(C, D) for C, ds in rows for D in ds])
```
