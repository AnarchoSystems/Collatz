"""Finite checks for the residue entropy coding and a compensation control."""
from itertools import product
from math import gcd
from splice_syndrome import correction, lap


def step(x,b):
    return (3*x+b)//2 if x%2 else x//2


def check_codes():
    cases = 0
    for b in (-1,1,5):
        for q in (2,3,4,5,6,9,10,12,25,27,35,64):
            odd = q//(q & -q)
            for k in (1,2,3):
                n = 2
                seen = set()
                for x in range(1,1+q*2**(n*k)):
                    y = x
                    trace = [x%q]
                    for _ in range(n):
                        u = y
                        w = []
                        for _ in range(k):
                            w.append(y%2)
                            y = step(y,b)
                        c,a = correction(w),sum(w)
                        assert c<3**k
                        assert 2**k*y-3**a*u==b*c
                        g = gcd(b,q)
                        h = q//g
                        rem = ((2**k*(y%q)-3**a*(u%q))//g*pow(b//g,-1,h))%h
                        recovered = rem+h*(c//h)
                        assert recovered==c
                        assert -b*c*pow(3**a,-1,2**k)%2**k==u%2**k
                        assert (3**a*(u%odd)+b*(c%q))*pow(2**k,-1,odd)%odd==y%odd
                        trace.extend((a,y%q,c//h))
                    key = tuple(trace)
                    assert key not in seen
                    seen.add(key)
                    cases += 1
    print("uniquely decoded starts",cases)


def compensation(q,m):
    # Choose a short steering tail after every orientation of m actual pairs.
    def word(bits):
        return tuple(v for a in bits for v in (a,1-a))
    for s in range(1,q):
        tails = {correction(word(bits))%q:word(bits) for bits in product((0,1),repeat=s)}
        if len(tails)==q:
            break
    assert len(tails)==q
    blocks = []
    for bits in product((0,1),repeat=m):
        u = word(bits)
        need = -3**s*correction(u)*pow(4**m,-1,q)%q
        blocks.append(u+tails[need])
    w = sum(blocks,())
    M = 2**len(w)
    # Choose a multiple of q in the required parity class, high enough for
    # every state in the finite trajectory to remain above the word width.
    x = q*(M*3**len(w)+(-correction(w)*pow(q*3**sum(w),-1,M))%M)
    visited = set()
    for block in blocks:
        assert x%q==0 and correction(block)%q==0
        for bit in block:
            assert x%2==bit and x not in visited
            visited.add(x)
            x = step(x,1)
    assert x%q==0
    print("compensated",q,len(blocks),"windows, steering pairs",s)


def controls():
    for x,b,t in ((1,1,2),(5,-1,3),(17,-1,11),(23,5,5),(1,107,106)):
        lap(x,b,t)
    # Full entry at modulus 2^k determines correction, yet not the exit.
    for k in range(1,9):
        q = 2**k
        for x in range(1,q+1):
            u,v = x,x+q
            for _ in range(k):
                assert u%2==v%2
                u,v = step(u,1),step(v,1)
            assert u%q != v%q
    print("mirror, +5, +107, and even modulus controls passed")


if __name__=="__main__":
    check_codes()
    controls()
    for q in (5,7,11,35):
        compensation(q,6)
