"""Finite controls for the affine maps of HORIZON H1, after readiness.
These tests concern the two residue maps only. Run from the repository root.
"""
from math import gcd


def cover(q, i, b, start):
    g = pow(4, 3**i, q)
    inv = pow(3, -1, q)
    seen = {start}
    frontier = seen
    while frontier:
        frontier = {
            ((2*h*y - b)*inv) % q
            for y in frontier for h in (1, g)
        } - seen
        seen |= frontier
    return seen


def main():
    for q, i, n in [(25, 0, 10), (35, 1, 2), (65, 1, 2), (143, 1, 10)]:
        g = pow(4, 3**i, q)
        assert n % 3 and pow(g, n, q) == 1
        for b in (1, -1, 5):
            d = gcd((1-g)*b, q)
            # If p divides d, the two maps fix -b mod p (when p | b
            # this is zero). The same statement holds mod d.
            start = -b % q
            reached = cover(q, i, b, start)
            assert all((y+b) % d == 0 for y in reached)
            if d == 1:
                assert all(len(cover(q, i, b, x)) == q for x in range(q))
            print(f"q={q:3} b={b:2} gcd={d:2} from -b: {len(reached):3}/{q}")


if __name__ == "__main__":
    main()
