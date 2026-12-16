"""Exact rational cycle and proper-divisor splice certificate. Python 3.10+."""
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd
from random import Random

T,A = 12480,7874
D = 2**T-3**A
Q = 23*1093*1399*2063
B = T//12


def alphabet(h):
    out = []
    for pos in combinations(range(12),h):
        c = sum(2**j*3**(h-1-i) for i,j in enumerate(pos))
        out.append((sum(1<<j for j in pos),c))
    return out


def build():
    assert 1<Q<D and D%Q == 0
    letters = {h:alphabet(h) for h in (7,8)}
    weights = [(i+1)*A//B-i*A//B for i in range(B)]
    powers = [pow(2,12*i,Q)*pow(3,A-(i+1)*A//B,Q)%Q for i in range(B)]
    tables = [[(v,c*powers[i]%Q) for v,c in letters[weights[i]]] for i in range(4)]
    left = {(x+y)%Q:(u,v) for u,x in tables[0] for v,y in tables[1]}
    rng = Random(107)
    for _ in range(40):
        tail = [rng.choice(letters[w]) for w in weights[4:]]
        z = -sum(c*p for (_,c),p in zip(tail,powers[4:]))
        for u,x in tables[2]:
            for v,y in tables[3]:
                hit = left.get((z-x-y)%Q)
                if hit:
                    masks = [*hit,u,v]+[s for s,_ in tail]
                    return [(s>>j)&1 for s in masks for j in range(12)]
    raise AssertionError("no correction found")


def check(w):
    c = 0
    for j,p in enumerate(w):
        if p:
            c = 3*c+(1<<j)
    assert len(w)==T and sum(w)==A and c%Q==0
    g = gcd(D,c)
    b = D//g
    assert g==Q and b.bit_length()==12436 and b%2==1 and gcd(b,Q)==1
    x = c//g
    y = x
    values = []
    for p in w:
        assert y%2==p and gcd(y,b)==1
        values.append(y)
        y = (3*y+b)//2 if p else y//2
    assert y==x and len(set(values))==T
    assert max(values)<384*min(values)
    assert (min(values)//b,max(values)//b+1)==(76815,29450362)
    # Every rotation succeeds at Q and fails at D.
    assert D==b*Q and all(v%b for v in values)
    print("period, weight, modulus, gcd, denominator bits",T,A,Q,g,b.bit_length())
    print("real range",min(values)//b,max(values)//b+1)
    # Exact word collision statistic, no floating point entropy estimates.
    k = 3*((T-1).bit_length()+1)//2
    windows = Counter(tuple((w+w)[i:i+k]) for i in range(T))
    print("length, words, sum of squared counts",k,len(windows),
          sum(n*n for n in windows.values()))
    assert (len(windows),sum(n*n for n in windows.values()))==(12395,12650)
    return b,values


def branching(w,b,values):
    # Every eligible modulus in the interval in claim 5.
    from math import isqrt, lcm
    widths = []
    moduli = range(isqrt(T)+1,isqrt(4*T)+1)
    modulus = lcm(*moduli)
    values = [x%modulus for x in values]
    for q in moduli:
        if gcd(b,q)!=1:
            continue
        inv = pow(b,-1,q)
        k = (q-1).bit_length()
        exits = defaultdict(set)
        doubled = w+w
        for i,x in enumerate(values):
            key = (x*inv%q,sum(doubled[i:i+k]))
            exits[key].add(values[(i+k)%T]*inv%q)
        widths.append(max(map(len,exits.values())))
    assert (len(widths),min(widths),max(widths))==(110,25,101)
    print("moduli, minimum and maximum largest exit set",len(widths),min(widths),max(widths))


def splice(w,b,values):
    # Derive contributions from the actual endpoints by the affine identity.
    assert T%3==0
    l = T//3
    sums = [0]
    for p in w+w:
        sums.append(sums[-1]+p)
    groups = defaultdict(list)
    for i in range(T):
        h = tuple(sums[i+(j+1)*l]-sums[i+j*l] for j in range(3))
        groups[h].append(i)
    h = max(groups,key=lambda h:len(groups[h]))
    inv = pow(b,-1,Q)
    columns = []
    for j,a in enumerate(h):
        factor = pow(2,j*l,Q)*pow(3,sum(h[j+1:]),Q)%Q
        columns.append([(2**l*values[(i+(j+1)*l)%T]-3**a*values[(i+j*l)%T])
                        *inv*factor%Q for i in groups[h]])
    X,Y,Z = columns
    assert all((x+y+z)%Q==0 for x,y,z in zip(X,Y,Z))
    assert len(set(Z))==len(Z)
    targets = {-z%Q:i for i,z in enumerate(Z)}
    errors = set()
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            k = targets.get((x+y)%Q)
            if k is not None and not i==j==k:
                errors.add((i,j,k))
    remove = {i for i,j,k in errors}
    n = len(X)-len(remove)
    print("weights, rows, foreign hits, retained",h,len(X),len(errors),n)
    assert n==1603 and not errors


if __name__=="__main__":
    w = build()
    b,values = check(w)
    branching(w,b,values)
    splice(w,b,values)
