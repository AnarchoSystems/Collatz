# A fixed prime along a cofinal subsequence

Write D(k) = 7^k (5 floor(log₂ x) + 74). For an escaping orbit,
the three predicates V_p(D(k)) > k cover all natural k by the
prime-return bound, where V counts shifted observations. The finite
cover lemma gives a fixed p winning at arbitrarily large indices.
This forces genuinely infinitely many divisible observations since
a finite set would bound V_p. It gives no bound on gaps between wins.

## Obstruction to upgrading cofinality to eventual dominance

Even nondecreasing unit-increment counts with the same deadline
guarantee do not suffice. For an abstract observation sequence, use three consecutive marks ending at each D(k)-1, colored in alternating blocks of 5 and 7. These triples are disjoint. At D(k) there are
3(k+1) marks so some color wins. Use block lengths 4^j for
j starting at zero. At the end of block j the inactive color has
at most 3(4^j-1)/3 = 4^j-1 marks, while the last index k is at
least 4^j-1. Thus neither color wins eventually at all deadlines.
This is a countermodel for the counting inference only. It need not
satisfy Collatz arithmetic or the disappearance condition.
