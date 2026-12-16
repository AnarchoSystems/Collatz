"""Exact cycle splice tests, including adversarial translations. Python 3.10+."""
from collections import defaultdict
from itertools import product
from math import gcd


def correction(w):
    c = 0
    for j,p in enumerate(w):
        if p:
            c = 3*c + (1 << j)
    return c


def width(k,h):
    return ((1 << (k-h))-1)*(3**h-2**h)


def compose(u,v):
    k,h,c = u
    l,g,d = v
    return k+l,h+g,3**g*c+(d << k)


def data(w):
    return len(w),sum(w),correction(w)


def small():
    for k in range(1,14):
        groups = defaultdict(list)
        for w in product((0,1), repeat=k):
            c = correction(w)
            groups[sum(w)].append(c)
            assert compose(data(w[:k//2]),data(w[k//2:])) == data(w)
        for h,cs in groups.items():
            assert len(set(cs)) == len(cs)
            assert max(cs)-min(cs) == width(k,h)
    assert 3**631 > 2**1000
    assert 3**1000 < 2**1585
    assert 400000**15 * 2 < 2**400
    assert 2*10**6 + 3*585*568 < 3*999000
    print("extrema and composition through 13 bits passed")


def lap(x,b,t):
    y = x
    w = []
    for j in range(t):
        w.append(y%2)
        y = (3*y+b)//2 if y%2 else y//2
        assert (y == x) == (j == t-1)
    D = 2**t-3**sum(w)
    assert D*x == b*correction(w)
    return tuple(w),abs(D)//gcd(D,b)


def split(w,i):
    v = w[i:]+w[:i]
    t = len(v)
    return tuple(data(v[t*j//3:t*(j+1)//3]) for j in range(3))


def test(x,b,t):
    w,d = lap(x,b,t)
    a = sum(w)
    rows = [split(w,i) for i in range(t)]
    def good(row):
        return all(width(t-k,a-h)<d for k,h,_ in row)
    selected = list(filter(good,rows))
    groups = defaultdict(list)
    for row in selected:
        groups[tuple(e[1] for e in row)].append(row)
    for batch in groups.values():
        for j in range(3):
            residues = {compose(u[j],v[(j+1)%3])[2]%d
                        for u,v in product(batch,repeat=2)}
            assert len(residues)==len(batch)**2
    n = len(selected)
    for column in zip(*selected):
        assert len(set(column))==n
    # Check every mixed triple, including ones with changed odd counts.
    hits = total = 0
    for i,r in enumerate(selected):
        for j,s in enumerate(selected):
            pair = compose(r[0],s[1])
            for l,v in enumerate(selected):
                _,h,c = compose(pair,v[2])
                accepted = h==a and c%d==0
                assert accepted == (i==j==l)
                hits += accepted
                total += 1
    assert hits == n
    print(b,x,t,n,max(map(len,groups.values()),default=0),total)
    return n


def library(x,b,t):
    # Test the entire library without the width restriction.
    w,d = lap(x,b,t)
    rows = [split(w,i) for i in range(t)]
    hits = set()
    for r,s,v in product(rows,repeat=3):
        triple = (r[0],s[1],v[2])
        _,h,c = compose(compose(*triple[:2]),triple[2])
        if h == sum(w) and c%d == 0:
            hits.add(triple)
    assert set(rows) <= hits
    foreign = len(hits-set(rows))
    print("full library",x,"foreign",foreign,"column sizes",
          *(len(set(col)) for col in zip(*rows)))
    return foreign


def negative_control():
    # A translation swallowing the entire denominator defeats unguarded splicing.
    w,d = lap(211,13,8)
    assert d==1
    rows = [split(w,i) for i in range(8)]
    for r,s,v in product(rows,repeat=3):
        triple = (r[0],s[1],v[2])
        if triple in rows or sum(p[1] for p in triple)!=sum(w):
            continue
        _,_,c = compose(compose(*triple[:2]),triple[2])
        assert c%d==0 and c%13!=0
        print("unguarded foreign splice",c)
        return
    raise AssertionError("missing foreign splice")


if __name__ == "__main__":
    small()
    for x,b,t,n in [(1,1,2,0),(5,-1,3,0),(17,-1,11,0),(23,5,5,0),
                    (187,5,27,0),(347,5,27,0),(19,73,60,36),
                    (7,85,100,100),(1,95,72,72),(1,107,106,106)]:
        assert test(x,b,t)==n
    for x,b,t in [(17,-1,11),(187,5,27),(347,5,27),(19,73,60)]:
        assert library(x,b,t)==0
    assert library(211,13,8)==22
    negative_control()
