"""R8: time-height frontier of ancestors in residue classes.

For the shortcut map T_b(x) = x/2 (even) or (3x+b)/2 (odd), a target m
and a modulus q, every y <= H with y = x (mod q) whose orbit first hits m
after h(y) steps is a witness for the class x.  The Pareto frontier of
(h(y), y) lists every depth at which the smallest known ancestor in the
class decreases.  Run: python3 scripts/steer_height.py [H].

Exact finite computation: h is obtained by forward iteration (checked
against the reverse BFS of scripts/steer.py for small cases), so every
reported witness is verified.  Nothing is claimed beyond y <= H.

Controls: b=-1 (mirror) has the disjoint basins of 1 and of the cycle
5 -> 7 -> 10; b=5 has the disjoint basins of 1 -> 4 -> 2 and of
23 -> 37 -> 58 -> 29 -> 46.  A collision test that predicts a merger of
two basins must fail for these pairs.
"""
import math
import sys

from array import array


def step(b, x):
    return x // 2 if x % 2 == 0 else (3 * x + b) // 2


def hit_times(b, m, H, cap=10_000):
    """h[y] = first t with T_b^t(y) = m, or -1 if y's orbit (up to cap
    steps) does not reach m.  Memoized for y <= H."""
    h = array('i', [-2]) * (H + 1)   # -2: unknown
    h[0] = -1
    if m <= H:
        h[m] = 0
    for y in range(1, H + 1):
        if h[y] != -2:
            continue
        path = []
        x = y
        seen = set()
        while True:
            if x <= H and h[x] != -2:
                base = h[x]
                break
            if x == m:
                base = 0
                break
            if x in seen or len(path) > cap:
                base = -1
                break
            seen.add(x)
            path.append(x)
            x = step(b, x)
        for k, z in enumerate(reversed(path), 1):
            if z <= H:
                h[z] = -1 if base < 0 else base + k
    return h


def frontier(h, q, x, H):
    """Pareto points (t, y): y = x mod q, y <= H, h(y) = t, and every
    smaller y in the class needs more than t steps.  Returned in order
    of decreasing time (increasing y)."""
    pts = []
    best = None
    y = x if x > 0 else q
    while y <= H:
        t = h[y]
        if t >= 0 and (best is None or t < best):
            pts.append((t, y))
            best = t
        y += q
    return pts


def summarize(name, b, m, qs, H):
    h = hit_times(b, m, H)
    reach = sum(1 for y in range(1, H + 1) if h[y] >= 0)
    print(f"{name}: b={b:+d}, target {m}, basin density up to H={H}: "
          f"{reach / H:.3f}")
    for q in qs:
        if math.gcd(q, 6 * abs(b)) != 1:
            continue
        fronts = [frontier(h, q, x, H) for x in range(q)]
        if any(not f for f in fronts):
            print(f"  q={q}: some class has no witness <= H")
            continue
        # earliest depth at which every class has a witness <= H
        tau_all = max(f[-1][0] for f in fronts)
        # smallest height per class and the depth at which it occurs
        low = [f[0] for f in fronts]
        hmin = max(y for _, y in low) / q
        tlow = max(t for t, _ in low)
        npts = sum(len(f) for f in fronts) / q
        # height needed at depth tau_all (worst class)
        at = max(min(y for t, y in f if t <= tau_all) for f in fronts)
        curve = []
        for dt in (0, 5, 10, 20, 40):
            worst = max(min(y for t, y in f if t <= tau_all + dt) for f in fronts)
            curve.append(f"{worst / q:.3g}")
        print(f"  q={q:3d}: all classes by depth {tau_all:3d} "
              f"(log_4/3 q = {math.log(q) / math.log(4 / 3):5.1f}, "
              f"worst height there {math.log(at) / math.log(q):.2f} in log_q); "
              f"min heights <= {hmin:.1f} q by depth {tlow:3d}; "
              f"{npts:.1f} frontier points per class; worst min height / q "
              f"at depth tau_all + 0,5,10,20,40: {', '.join(curve)}")
    return h


def main():
    H = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000
    qs = [5, 7, 11, 13, 25, 49, 101, 211, 401]
    summarize("ordinary", 1, 1, qs, H)
    summarize("mirror good", -1, 1, qs, H)
    summarize("mirror cycle", -1, 5, qs, H)
    summarize("+5 good", 5, 1, qs, H)
    summarize("+5 cycle", 5, 23, qs, H)


if __name__ == "__main__":
    main()
