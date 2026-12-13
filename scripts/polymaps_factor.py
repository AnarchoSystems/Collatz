"""Exact factor tests on the original permutation sweep. No orbit cutoff."""
from itertools import product
from math import isqrt


def factors(a, b, c):
    # For P=(uk+v)(wk+t) with u even, v odd, u*w=a and
    # (w*v-u*t)^2=b^2-4ac. Try both signed square roots.
    D = b*b-4*a*c
    if D < 0 or isqrt(D)**2 != D:
        return
    for u in range(2, a+1, 2):
        if a % u:
            continue
        w = a//u
        for sign in (-1, 1):
            s = isqrt(D)*sign
            v, t = (b+s)//(2*w), (b-s)//(2*u)
            if v % 2 and (u*w, u*t+w*v, v*t) == (a,b,c):
                yield u,v,w,t


def sweep():
    counts = dict(grows=0, equal=0, drops=0, irreducible=0)
    for a,b,c in product([2,4,6], [-3,-1,1,3,5], range(8)):
        if any(a*k*k+b*k+c < 0 for k in range(50)):
            continue
        f = max(factors(a,b,c), default=None)
        if f is None:
            counts['irreducible'] += 1
            continue
        u,v,w,t = f
        if u>2 or v>1:
            # At k=3 and above, the first factor exceeds 2k+1.
            assert 3*u+v > 7 and 3*w+t > 0
            counts['grows'] += 1
        elif v==1:
            counts['equal'] += 1
            print('equal', (a,b,c), f)
        else:
            counts['drops'] += 1
            print('drops', (a,b,c), f)
    return counts


if __name__ == '__main__':
    print(sweep())
