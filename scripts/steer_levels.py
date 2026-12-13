"""Explicit steering at 3-adic level i (HORIZON.md H1; Lean: optional/sieve/Sieve/Steer.lean).

For a prime q >= 5 let N = ord_q(4), i = v_3(N), M = 3^(i+1), K = <4^M> mod q
and n = |K| = N / 3^i. Ancestors are kept in the class z = -1 (mod M). A
steered step from such a y uses z = (2*4^e*y - 1)/3 with z = -1 (mod M).
The check confirms, for every k, that the residues mod q reached after k
steered steps number at least min(q, k(n-1)+1), that each steered step costs
at most 2*M*n - 1 shortcut steps (Lean: `cost`), and that all residues are
reached after ceil((q-1)/(n-1)) steps. Primes with n = 1 (ord_q(4) a power
of 3) are outside the theorem and are listed. One representative per class
mod 3*M*q is kept, so a pass is a valid lower bound. Run: python3
scripts/steer_levels.py [limit] (default 200, about a minute).
"""
import sys


def order(a, q):
    k, x = 1, a % q
    while x != 1:
        x = x * a % q
        k += 1
    return k


def is_prime(n):
    return n > 1 and all(n % p for p in range(2, int(n ** .5) + 1))


def v3(n):
    a = 0
    while n % 3 == 0:
        n //= 3
        a += 1
    return a


def main(limit=200):
    bad, skipped, checked = 0, [], 0
    for q in range(5, limit):
        if not is_prime(q):
            continue
        N = order(4, q)
        i = v3(N)
        M = 3 ** (i + 1)
        n = N // 3 ** i
        if n < 2:
            skipped.append(q)
            continue
        zeta = M - 1
        m = next(x for x in range(2, 10 ** 6) if x % M == zeta and x % q)
        frontier = {m % (3 * M * q): m}
        K = -(-(q - 1) // (n - 1))
        c = 1
        for k in range(1, K + 1):
            new, worst = {}, 0
            for y in frontier.values():
                for e in range(0, M * n):
                    w = 2 * 4 ** e * y - 1
                    if w % 3:
                        continue
                    z = w // 3
                    if z % M != zeta:
                        continue
                    new.setdefault(z % (3 * M * q), z)
                    worst = max(worst, 2 * e + 1)
            frontier = new
            c = len({z % q for z in frontier.values()})
            if c < min(q, k * (n - 1) + 1):
                print("FAIL count", q, k, c)
                bad += 1
            if worst > 2 * M * n - 1:
                print("FAIL cost", q, worst)
                bad += 1
        if c != q:
            print("FAIL cover", q, c)
            bad += 1
        checked += 1
    print(f"{checked} primes 5 <= q < {limit} checked; outside the theorem "
          f"(ord_q(4) a power of 3): {skipped}")
    print("all bounds hold" if bad == 0 else f"{bad} failures")
    return bad


if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 200) else 0)
