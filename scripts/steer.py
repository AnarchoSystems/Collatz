"""D2 of Collatz/QUEUE.md: first time a multiple of q can reach a target m.

tau(q, m) = least t such that some y with q | y has T^t(y) = m, where
T(x) = x/2 or (3x+1)/2 (the map `run` of Progressions.lean). Computed by
exact reverse breadth-first search over the inverse tree of m. Also
records the least y at that first depth, and compares tau with log q / log(4/3), the
depth at which the inverse tree ((4/3)^t ancestors) first has about q
elements.
"""
import math
import sys


def preimages(n):
    yield 2 * n
    if n % 3 == 2:
        yield (2 * n - 1) // 3


def tau(q, m, limit=80):
    level = {m}
    for t in range(limit + 1):
        hits = [y for y in level if y % q == 0 and y > 0]
        if hits:
            return t, min(hits), len(level)
        level = {p for n in level for p in preimages(n)}
    return None


def main():
    targets = [1, 5, 7] if len(sys.argv) < 2 else [int(a) for a in sys.argv[1:]]
    qs = [q for q in range(5, 3000) if q % 2 and q % 3]
    for m in targets:
        assert m % 3 != 0
        worst = 0
        rows = []
        for q in qs:
            r = tau(q, m)
            assert r is not None, (q, m)
            t, y, size = r
            ref = math.log(q) / math.log(4 / 3)
            worst = max(worst, t - ref)
            rows.append((q, t, y, ref))
        excess = [t - ref for (_, t, _, ref) in rows]
        big = max(rows, key=lambda r: r[1] - r[3])
        ysz = max(math.log(y) / math.log(q) for (q, t, y, _) in rows if q > 100)
        print(f"m={m}: 5<=q<3000 coprime to 6; tau - log_(4/3) q in "
              f"[{min(excess):.1f}, {max(excess):.1f}], mean {sum(excess)/len(excess):.2f}; "
              f"worst q={big[0]} tau={big[1]}; max log y/log q (q>100) = {ysz:.2f}")
    # powers of 2 are reached at once by doubling, so they are excluded above
    for q in [2**10, 5**5, 7**4, 11**3]:
        print(f"q={q}: tau(q,1) = {tau(q, 1)[0]}, log_(4/3) q = {math.log(q)/math.log(4/3):.1f}")


if __name__ == "__main__":
    main()
