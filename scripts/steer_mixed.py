"""Residue controls for Mixed.lean. Run python3 scripts/steer_mixed.py.

Try every cyclic shift of a consecutive set of representatives and
measure the number of rounds to cover the ring. The tests
are on residue maps only. The mirror and +5 use the signed intercept.
"""
from math import gcd


def controls(q, i, floating, b):
    g = pow(4, 3**i, q)
    d = gcd(g-1, q)
    assert gcd(6*b, q) == 1
    if floating:
        assert pow(g, 3, q) == 1
    u = pow(3, -1, q)
    c = -b if floating else -u*b
    edges = [tuple((2*u*h*x+c) % q for h in (1, g)) for x in range(q)]
    worst = 0
    for offset in range(q):
        # Start with one seed for each coset, shifted by offset.
        seen = frontier = {(offset+r) % q for r in range(d)}
        depth = 0
        while len(seen) < q:
            frontier = {z for x in frontier for z in edges[x]} - seen
            assert frontier
            seen |= frontier
            depth += 1
        worst = max(worst, depth)
    assert worst <= q-1
    return d, worst


if __name__ == "__main__":
    for q, i, floating in [(7*19, 1, True), (7*163, 3, True),
                           (7*11, 1, False), (7*19*5, 2, False)]:
        print(q, {b: controls(q, i, floating, b)
                  for b in (1, -1, 5) if gcd(q, b) == 1})
