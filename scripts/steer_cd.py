"""Explicit steering by Cauchy-Davenport (HORIZON.md, lead H1).

Map: T(y) = y/2 (y even), (3y+b)/2 (y odd), b odd and prime to 3.
Inverse odd step z -> (2z - b)/3, allowed when 2z = b (mod 3), i.e.
z = r := 2b (mod 3). Steered inverse step from a ready y (y = r mod 3):

    y -> z_e = (2 * 4^e * y - b) / 3     (one odd step to 4^e * y, then 2e halvings)

4^e mod 9 runs through 1, 4, 7, so exactly one class e0 mod 3 makes
z_e ready again, and every e = e0 + 3s works, because 64 = 1 (mod 9).
Modulo a prime q > 3 the factor 4^e then ranges over the coset
4^e0 * H, H = <64>. If 3 does not divide ord_q(4), H = <4> and the coset
does not depend on e0. Unrolling k steered steps and substituting
g_i = h_{i+1} ... h_k gives a sum of k dilates of H plus a constant, so
Cauchy-Davenport yields

    #{residues mod q reached after k steered steps} >= min(q, k(|H|-1)+1).

Each steered step costs 2e + 1 shortcut steps with e <= e0 + 3(|H|-1)
<= 3|H| - 1, hence at most 6|H| - 1, so all residues mod q are reached
within 6|H| * ceil((q-1)/(|H|-1)) <= 12(q-1) shortcut steps.
(Corrected 2026-12-13: the first version counted e + 1 per step.) This script checks the bound for small primes, for b = 1 (the
Collatz map), b = -1 (the 3x-1 mirror) and b = 5 (the +5 factory).
Only a lower bound on the reached residues is tracked (one integer per
class mod 729q), so a pass is a valid check of the inequality.
"""
import sys


def order(a, q):
    k, x = 1, a % q
    while x != 1:
        x = x * a % q
        k += 1
    return k


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** 0.5) + 1))


def levels(q, b, m, K):
    r = (2 * b) % 3
    assert m % 3 == r
    H = order(64, q)
    frontier = {m}
    counts, cost = [], 0
    for _ in range(K):
        new, worst = {}, 0
        for y in frontier:
            for e in range(0, 3 * H):
                z = 2 * 4 ** e * y - b
                if z % 3:
                    continue
                z //= 3
                if z > 0 and z % 3 == r:
                    new.setdefault(z % (729 * q), z)
                    worst = max(worst, 2 * e + 1)
        frontier = set(new.values())
        cost += worst
        counts.append(len({z % q for z in frontier}))
    return counts, H, cost


def main(limit=200):
    bad = 0
    for b in (1, -1, 5):
        checked = 0
        for q in range(5, limit):
            if not is_prime(q) or q == 5 and b == 5:
                continue
            if order(4, q) % 3 == 0:
                continue
            r = (2 * b) % 3
            m = next(n for n in range(7, 40) if n % 3 == r and n % q)
            H = order(64, q)
            K = -(-(q - 1) // (H - 1))
            counts, H, cost = levels(q, b, m, K)
            for k, c in enumerate(counts, 1):
                if c < min(q, k * (H - 1) + 1):
                    print("FAIL", b, q, k, c)
                    bad += 1
            if counts[-1] != q or cost > 6 * H * K:
                print("FAIL cover", b, q, counts, cost)
                bad += 1
            checked += 1
        print(f"b={b}: {checked} primes q<{limit} with 3 not dividing ord_q(4) checked")
    print("all bounds hold" if bad == 0 else f"{bad} failures")
    return bad


if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 200) else 0)
