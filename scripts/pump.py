"""Small exact checks for the two insertions in Collatz/QUEUE.md.

Large periods are intentional. Never construct 2**t for the large case.
"""
from math import gcd


def lap(b, x, t):
    states = []
    for _ in range(t):
        states.append(x)
        x = (3*x+b)//2 if x % 2 else x//2
    assert x == states[0]
    return states


def parameters(states):
    a = C = 0
    for i, x in enumerate(states):
        if x % 2:
            C = 3*C + 2**i
            a += 1
    D = 2**len(states) - 3**a
    g = gcd(C, D)
    return C, D, g


def pump(b, x, t, modulus, extra):
    states = lap(b, x, t)
    C, D, g = parameters(states)
    assert x % 2 and (C//g, D//g) == (x, b)
    delta = 2**t * (2**extra-1)
    assert delta % (C*modulus) == 0
    new_b = (D+delta)//g
    assert gcd(C, D+delta) == g and (new_b-b) % modulus == 0
    new = lap(new_b, x, t+extra)
    assert new[t] == 2**extra*x
    assert [z%2 for z in new] == [z%2 for z in states]+[0]*extra
    return new_b, new


if __name__ == '__main__':
    seed = lap(2521, 31, 50)
    assert min(seed) == 31 and len(set(seed)) == 50 and gcd(2521, 31) == 1
    print('mod 2520 seed', parameters(seed))
    # Two laps of 1 give C=D=7. The odd part of C*8 divides 2^3-1.
    b, first = pump(1, 1, 4, 8, 3)
    x = first[2]
    C, D, g = parameters(lap(b, x, 7))
    j = next(i for i in range(1, 1000) if pow(2, i, C) == 1)
    final, states = pump(b, x, 7, 8, j)
    assert min(states) == x > 1 and gcd(x, final) == 1 and final % 8 == 1
    print('mod 8', b, x, C, j, final, len(states))
