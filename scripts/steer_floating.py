"""Exact integer checks of both moves at exceptional primes, HORIZON H1.

Run python3 scripts/steer_floating.py from the root. Tests one positive
representative of each compatible class modulo q * 3^(i+3), with the
q residue in the transformed coordinate v = 2*y-b.
"""
from math import gcd


def moves(y, b, d):
    # d = 3^i. Gain one ternary digit without changing the q residue.
    assert (y + b) % (9*d) == 0
    r, = [r for r in range(3) if (4**(3*d*r)*y + b) % (27*d) == 0]
    for j in (0, 1):
        e = 3*d*(r+j)
        w = 4**e*y
        z, rem = divmod(2*w-b, 3)
        assert not rem and z > 0 and z % 2 and (3*z+b)//2 == w
        a = 4**(d*j)*z
        assert (a+b) % (9*d) == 0
        assert 2*(d*j+e)+1 <= 20*d+1
        yield a


def check(q, i, b):
    d = 3**i
    g = pow(4, d, q)
    assert pow(g, 3, q) == 1 and gcd(6*b*(1-g), q) == 1
    edges = {}
    for k in range(2, 2+3*q):
        y = 9*d*k-b
        v = (2*y-b) % q
        actual = tuple((2*z-b) % q for z in moves(y, b, d))
        expected = tuple((2*pow(3, -1, q)*h*v-b) % q for h in (1, g))
        assert actual == expected
        edges[v] = actual
    assert len(edges) == q
    diameter = 0
    for v in edges:
        seen = frontier = {v}
        depth = 0
        while len(seen) < q:
            frontier = {z for x in frontier for z in edges[x]} - seen
            assert frontier
            seen |= frontier
            depth += 1
        diameter = max(depth, diameter)
    assert diameter <= q-1
    return diameter


if __name__ == "__main__":
    for q, i in [(7, 0), (19, 1), (73, 1), (163, 3), (19*73, 1)]:
        print(q, {b: check(q, i, b) for b in (1, -1, 5)})
