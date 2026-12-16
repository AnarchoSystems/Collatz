"""Two panels of fifty triangle networks on separate parity windows. Run without -O."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod


def step(x,b):
    return (3*x+b)//2 if x%2 else x//2


def factory(t,a):
    # A balanced cyclic word. The correction at its origin is a start for b=D.
    x = 0
    for j in range(t):
        if (j+1)*a//t > j*a//t:
            x = 3*x+2**j
    b = 2**t-3**a
    y = x
    for j in range(t):
        assert y%2 == (j+1)*a//t-j*a//t
        y = step(y,b)
        assert (y == x) == (j == t-1)
    return x,b


def windows(x,b,k,n):
    values = [x]
    for _ in range(n+3*k):
        values.append(step(values[-1],b))
    columns = []
    for shift in (0,k,2*k):
        starts = values[shift:shift+n]
        assert len(set(starts)) == n and max(starts) < 2**k
        for i,s in enumerate(starts):
            c = a = 0
            for j in range(k):
                if values[shift+i+j]%2:
                    c = 3*c+2**j
                    a += 1
            assert -b*c*pow(3**a,-1,2**k) % 2**k == s
        columns.append(starts)
    return columns


def candidates(n):
    dims = [d for d in product(range(5,25),repeat=3) if prod(d)**2 < n**3]
    return sorted(dims,key=lambda d:(-min(prod(d)//v for v in d),-prod(d),d))[:50]


@cache
def features(x,b,k):
    c = a = word = area = 0
    start = x
    for j in range(k):
        if x%2:
            c = 3*c+2**j
            a += 1
            word += 2**j
        area += x
        x = step(x,b)
    return (start,word,c,area,x,start*x,start**2+word,
            word+c,area+word,start+3**a)


def test(columns,translation,k,mixed):
    # At AB compare x_k, at BC compare x_2k, at CA compare x_2k.
    # A and B can advance their own decoded states to the relevant dates.
    _,middle,end = columns
    n = len(middle)
    dims = candidates(n)
    assert len(set(dims)) == 50
    masks = defaultdict(int)
    counts = []
    cases = [(d,h//5 if mixed else 0) for h,d in enumerate(dims)]
    if mixed is None:
        cases += [(d,h//5) for h,d in enumerate(dims) if h>=5]
    for h,((a,b,c),f) in enumerate(cases):
        y = [features(v,translation,k)[f] for v in middle]
        z = [features(v,translation,k)[f] for v in end]
        pairs = defaultdict(list)
        for l,v in enumerate(z):
            pairs[v%b,v%c].append(l)
        count = 0
        for i,u in enumerate(y):
            for j,v in enumerate(y):
                if (u-v)%a:
                    continue
                for l in pairs[z[j]%b,z[i]%c]:
                    if not i == j == l:
                        masks[i,j,l] |= 1<<h
                        count += 1
        counts.append(count)
    # A private false accept forces that coefficient to vanish modulo 2^q.
    private = Counter(m for m in masks.values() if m.bit_count()==1)
    print("minimum private count",min(private.values()))
    print("false accepts",min(counts),max(counts),"private witnesses",len(private))
    assert len(private)==len(cases)
    return min(private.values())


if __name__ == "__main__":
    for x,b,k,expected in [(837799,1,31,(296,1257,248)),
                           (*factory(485,306),510,(100,863,89)),
                           (*factory(1054,665),1080,(8,1086,8))]:
        print("translation sign",b>0,"width",k)
        columns = windows(x,b,k,128)
        results = tuple(test(columns,b,k,m) for m in (False,True,None))
        assert results == expected
    for x,b,t in [(5,-1,3),(17,-1,11),(23,5,5),(5,5,2)]:
        y = x
        for j in range(t):
            y = step(y,b)
            assert (y==x)==(j==t-1)
        windows(x,b,8,t)
