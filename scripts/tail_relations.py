"""Finite adversarial tests of the tail relation argument. Python 3.9+."""
from itertools import product


def multiply(q):
    return [8*a-9*b for a,b in zip((0,)+q, q+(0,))]


def dot(p,x):
    return sum(a*b for a,b in zip(p,x))


def check():
    count = 0
    for q in product(range(-2,3), repeat=8):
        if sum(q) or not any(q):
            continue
        p = multiply(q)
        cost = sum(map(abs,p))
        assert cost >= 34
        assert (cost == 34) == (sum(map(abs,q)) == 2)
        count += 1
    print("balanced nonzero quotients",count)
    for b in (-1,1,5):
        for bits in product(range(2),repeat=6):
            # Realize each word independently with an odd initial x.
            modulus = 8**len(bits)
            c = sum(b*e*8**j*9**(5-j) for j,e in enumerate(bits))
            u = [modulus+(-c*pow(9**6,-1,modulus))%modulus]
            for e in bits:
                y,r = divmod(9*u[-1]+b*e,8)
                assert r == 0
                x = 2*u[-1]-5*b
                for bit in (1,1-e,e):
                    assert x%2 == bit
                    x = (3*x+b)//2 if bit else x//2
                assert x == 2*y-5*b
                u.append(y)
            for i in range(6):
                for j in range(i):
                    q = tuple(int(k==i)-int(k==j) for k in range(6))
                    assert dot(multiply(q),u) == b*(bits[i]-bits[j])
    # Zero leading amplitude in the mirror permits even one-term repeats.
    for u in (0,1):
        assert 8*u == 9*u-u
    print("192 signed words and all digit pairs passed")


if __name__ == "__main__":
    check()
