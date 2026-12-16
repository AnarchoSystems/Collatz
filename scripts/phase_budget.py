"""Certify the rational thresholds in PhaseBudget.md without floating point."""
from fractions import Fraction as F


def series(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    lo = 2*sum(z**j/j for j in range(1,32,2))
    return lo, lo + 2*z**33/(33*(1-z*z))


def log_bounds(x):
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    return tuple(a+k*b for a,b in zip(series(x),series(F(2))))


def check():
    for R,n in [(3000,138),(3005,142),(3100,297),(3150,589),
                (3200,3515),(3210,17000)]:
        upper = log_bounds(F(R,3000))[1]/log_bounds(F(3))[0]
        d = F(int(upper*10**10)+1,10**10)
        p = F(1,n)
        x = p/(1-d)
        assert 0 < x < F(1,2)
        H = sum(y*log_bounds(1/y)[1] for y in (x,1-x))/log_bounds(F(2))[0]
        gap = (1-p)/16 - d - (1-d)*H
        assert gap > 0
        print(R,n,"certified margin above",int(gap*10**9),"billionths")


if __name__ == "__main__":
    check()
