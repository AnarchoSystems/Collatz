"""R5 controls. Test the lift and final doublings given a ready residue.
Run python3 scripts/steer_ternary.py. No assumption about the inverse tree
is tested by constructing the ready representative with CRT.
"""
from math import gcd


def check(q, k, b):
    phi = sum(gcd(q, x) == 1 for x in range(q))
    i = 0
    while phi % 3 == 0:
        i += 1
        phi //= 3
    n = 2 * phi
    d = 3**k
    count = 0
    for x in range(1, 101):
        if x % 3 == 0:
            continue
        start = x.bit_length()
        a = next(a for a in range(start, start+d) if (-b*2**a-x) % d == 0)
        # Match x after doubling while starting ready.
        u = 3**(i+1)
        v = x * pow(2, -a, q) % q
        z = u * (((v+b)*pow(u, -1, q)) % q + 2*q) - b
        assert z > 0 and z % q == v and (z+b) % u == 0
        w = z
        total = 0
        for j in range(i, i+k):
            p = n*3**j
            s, = [s for s in range(3) if (pow(4, p*s, 3**(j+2))*w+b) % 3**(j+2) == 0]
            w *= 4**(p*s)
            total += p*s
            assert w % q == v
        y = 2**a*w
        assert y > x and (y-x) % (q*d) == 0
        assert total <= 3**i*n*d and y >> (a+2*total) == z
        count += 1
    return count


if __name__ == "__main__":
    for b in (1, -1, 5):
        cases = sum(check(q, k, b) for q in (1, 7, 25, 133) for k in range(5))
        print(f"b={b}: {cases} ready representatives checked")
