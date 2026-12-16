"""Finite witnesses for edit fibers. Run from repository root with Python 3.10+."""
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

from splice_syndrome import correction, lap, split, compose

P = 758220738610850598278215965863
CERT = {
    P: (5, [2,29,53,5623,143791,305064736007220491]),
    5623: (5,[2,3,937]),
    937: (5,[2,2,2,3,3,13]),
    143791: (6,[2,3,5,4793]),
    4793: (3,[2,2,2,599]),
    599: (7,[2,13,23]),
    305064736007220491: (2,[2,5,7,17,31,673,10993,1117769]),
    673: (5,[2,2,2,2,2,3,7]),
    10993: (7,[2,2,2,2,3,229]),
    229: (6,[2,2,3,19]),
    1117769: (3,[2,2,2,139721]),
    139721: (15,[2,2,2,5,7,499]),
    499: (7,[2,3,83]),
}


def prime(p):
    if p < 100:
        assert p >= 2 and all(p%q for q in range(2,isqrt(p)+1))
        return
    g, factors = CERT[p]
    assert prod(factors)==p-1 and pow(g,p-1,p)==1
    for q in set(factors):
        prime(q)
        assert gcd(pow(g,(p-1)//q,p)-1,p)==1


def suffix_count(k,h):
    # Prepend a bit only if the resulting suffix stays subcritical.
    counts = {0:1}
    for l in range(1,k+1):
        counts = {j:counts.get(j,0)+counts.get(j-1,0) for j in range(h+1)
                  if 3**j <= 2**l}
    return counts.get(h,0)


def pairs(q):
    residues = {0}
    n = 0
    while len(residues)<q:
        residues = {(3*c+v*4**n)%q for c in residues for v in (1,2)}
        n += 1
        assert n <= q-1
    return n


def small():
    for k in range(1,13):
        counts = [0]*(k+1)
        for w in product((0,1),repeat=k):
            if all(3**sum(w[-l:])<=2**l for l in range(1,k+1)):
                h = sum(w)
                assert 2*correction(w) <= h*2**k
                counts[h] += 1
        for h,n in enumerate(counts):
            assert n == suffix_count(k,h)
            if 3**h <= 2**k:
                assert k*n>=comb(k,h)
    for q in range(5,501):
        if gcd(q,6)!=1:
            continue
        L = 1
        while 3**(L-1)<q:
            L += 1
        for r in range(1,q):
            a = r
            for _ in range(L):
                if 7*min(a,q-a)>=q:
                    break
                a = (4*a*pow(3,-1,q))%q
            else:
                raise AssertionError((q,r))
        assert pairs(q)<=min(q-1,8*q.bit_length()*L)
    print("suffix counts through 12 bits and unit moduli through 500 passed")


def composite():
    w,d = lap(187,5,27)
    assert d==71*14303 and all(14303%j for j in range(2,120))
    v = w[-16:]
    c = correction(v)
    assert sum(v)==8 and c==27413
    found = set()
    for pos in combinations(range(16),8):
        u = tuple(int(i in pos) for i in range(16))
        if (correction(u)-c)%71==0 and all(3**sum(u[-l:])<=2**l for l in range(1,17)):
            z = correction(w[:-16]+u)%d
            assert z%71==0 and (z==0)==(u==v)
            found.add(z)
    assert len(found)==50
    print("composite modulus, distinct residues in zero fiber",len(found))


def example():
    prime(P)
    w,d = lap(1,107,106)
    assert d==P
    groups = {}
    for i in range(len(w)):
        row = split(w,i)
        groups.setdefault(tuple(e[1] for e in row),[]).append(row)
    batch = max(groups.values(),key=len)
    residues = set()
    for i,j,k in product(range(len(batch)), repeat=3):
        _,_,c = compose(compose(batch[i][0],batch[j][1]),batch[k][2])
        assert (c%d==0)==(i==j==k)
        residues.add(c%d)
    print("prime modulus, fixed weights, rows, distinct sums",d,
          tuple(e[1] for e in batch[0]),len(batch),len(residues))
    assert len(residues)==121
    rows = [split(w,i) for i in range(len(w))]
    residues.clear()
    hits = 0
    for i,j,k in product(range(len(w)),repeat=3):
        _,a,c = compose(compose(rows[i][0],rows[j][1]),rows[k][2])
        if a==sum(w):
            assert (c%d==0)==(i==j==k)
            residues.add(c%d)
            hits += 1
    assert (hits,len(residues))==(57909,57795)
    print("full clock-matched sample",hits,len(residues))
    for k in range(len(w)-1,0,-1):
        v = w[-k:]
        h = sum(v)
        if h*2**k < 2*d and correction(v)<d:
            assert 3**h <= 2**k
            n = suffix_count(k,h)
            assert (k,h,n)==(94,47,472068369318573735712101763)
            print("edited length, weight, certified distinct residues",k,h,n)
            return
    raise AssertionError("no window")


if __name__=="__main__":
    small()
    composite()
    example()
