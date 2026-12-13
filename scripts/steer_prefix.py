"""Finite controls for the forward prefix in Sieve/Uniform.lean.
Run python3 scripts/steer_prefix.py. Only the prefix is tested here.
"""


def run(n, t, b):
    odds = 0
    for _ in range(t):
        if n % 2:
            n = 3*n+b
            odds += 1
        n //= 2
    return n, odds


def check(b):
    cases = 0
    for d in range(1, 129):
        r, a = d, 0
        while r % 2 == 0:
            r //= 2
            a += 1
        for x in range(65):
            bit, = [j for j in (0, 1) if run(x+d*j, a, b)[0] % 2]
            y, s = run(x+d*bit, a+1, b)
            assert y % 3 and 1 <= s <= a+1
            for j in (0, 1, 2, 17):
                assert run(x+d*(bit+2*j), a+1, b) == (y+r*3**s*j, s)
            cases += 1
    return cases


if __name__ == "__main__":
    for b in (1, -1, 5):
        print(f"b={b}: {check(b)} progressions checked")
