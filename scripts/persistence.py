"""Measure the finite sums in obstructions/transport/Persistence.lean using exact integers.

For the comparison map only, discard entire starts that hit its odd fixed
point 1 during the observation period. Remaining starts give a lower bound.
"""

from functools import cache


def measure(k, sign):
    n = 1 << k

    @cache
    def segment(x, level):
        # Return endpoint, odd count, charges from smallest to largest width,
        # and whether we visited 1. Reuse common tails across input orbits.
        if level == 0:
            end = (3*x + sign)//2 if x % 2 else x//2
            return end, x % 2, (), x == 1 or end == 1
        mid, a, left, seen = segment(x, level-1)
        end, b, right, later = segment(mid, level-1)
        extra = max(0, 40*min(a, b) - 21*(1 << (level-1)))
        sums = tuple(i+j for i, j in zip(left, right)) + (extra**2,)
        return end, a+b, sums, seen or later

    totals = [0]*k
    included = 0
    for start in range(1, n+1):
        _, _, sums, hit = segment(start, k)
        if sign == -1 and hit:
            continue
        included += 1
        for i, value in enumerate(sums):
            totals[i] += value
    segment.cache_clear()
    return included, totals


if __name__ == "__main__":
    print("map k starts peak_width peak/N^2 last/N^2")
    for k in (6, 8, 10, 12, 14, 16):
        for sign in (1, -1):
            count, totals = measure(k, sign)
            peak = max(totals)
            width = 2 << totals.index(peak)
            print(f"{sign:+} {k} {count} {width} {peak/4**k:.6f} {totals[-1]/4**k:.6f}")
