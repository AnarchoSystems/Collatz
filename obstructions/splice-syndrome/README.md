# Foreign splices and the cost of detecting them

[Paper proof and hypotheses](../../Collatz/OutsideMethods/splice-syndrome.md).
Run python3 -B scripts/splice_syndrome.py from the root.
The [script](../../scripts/splice_syndrome.py) checks all words of lengths
1 through 13 for correction diameter, injectivity at fixed weight and
composition. It also checks the numerical inputs to the asymptotic
inequality and exercises the ordinary 1 lap, mirror 5 and 17, and
+5 laps through 23, 187 and 347. No date passes the sufficient width
condition on those short laps. Testing just them would be vacuous.

| b | start | least period | retained dates | largest fixed-weight group | splices checked |
| --- | --- | --- | --- | --- | --- |
| 73 | 19 | 60 | 36 | 4 | 46656 |
| 85 | 7 | 100 | 100 | 6 | 1000000 |
| 95 | 1 | 72 | 72 | 5 | 373248 |
| 107 | 1 | 106 | 106 | 5 | 1191016 |

Only the expected diagonal passed on the retained dates. Pair sums
were tested in each fixed-weight group for all three cyclic orders.
These cycles show why the diagonal itself gives no contradiction.

Removing the width test on the mirror lap at 17 gives only 7,9,9
distinct pieces in the columns of 11 dates. Even with no foreign
words the date labels then give extra hits. On the +5 laps at 187
and 347, and +73 at 19, the full libraries give exact diagonals,
so the width condition is not necessary.

At b=13, start 211, period eight and five odd inputs, D=13 but d=1.
The full library gives 22 distinct passing words outside the rotations.
One has correction 227, hence start 227. Testing modulo D instead of
the reduced modulus would even reject genuine rows such as 211.

The divisibility filter needs an upper bound on representation cost
specific to ordinary cycles. Exact low-degree interpolation and very
short Fourier approximations face the lower bounds in the paper note.
No claim is made for escape.
