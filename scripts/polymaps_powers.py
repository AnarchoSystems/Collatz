"""One-step preimages of S for the chain maps h(y) = ((y+1)/2)^n.

A preimage d = 2^W v - 1 (v odd >= 3) needs 2^W v^(n+1) + 1 = v^n + 2^N.
Then W = v_2(v^n - 1) and v^(n+1) - oddPart(v^n - 1) = 2^m with
0 < v^(n+1) - 2^m < v^n. For each m only v = ceil(2^(m/(n+1))) can satisfy
the last inequality, since the next (n+1)-th power is more than v^n away.
So scanning m < M covers every v < 2^((M-1)/(n+1)). The PowPre n statement
(Collatz/polymaps/Linear.lean) says there is no solution.
Usage: python3 scripts/polymaps_powers.py M n1 n2 ...
"""
import sys


def iroot_ceil(x, k):
    """Smallest v with v^k >= x."""
    v = 1 << ((x.bit_length() + k - 1) // k)
    while True:
        u = ((k - 1) * v + x // v ** (k - 1)) // k
        if u >= v:
            break
        v = u
    while v ** k > x:
        v -= 1
    while v ** k < x:
        v += 1
    return v


def scan(M, n):
    near, sols = 0, []
    for m in range(1, M):
        x = 1 << m
        v = iroot_ceil(x + 1, n + 1)
        if v % 2 == 0 or v < 3:
            continue
        vn = v ** n
        k = v * vn - x
        if 0 < k < vn:
            near += 1
            t = vn - 1
            o = t >> ((t & -t).bit_length() - 1)
            if o == k:
                sols.append(v)
    return near, sols


if __name__ == "__main__":
    M = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    ns = [int(a) for a in sys.argv[2:]] or list(range(1, 11))
    for n in ns:
        near, sols = scan(M, n)
        print(f"n={n}: m<{M} (v < 2^{(M - 1) // (n + 1)}), near misses {near}, solutions {sols}")
