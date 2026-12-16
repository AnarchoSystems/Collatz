"""Exact full-denominator gap and adversarial probe tests, Python 3.10+."""
from itertools import product
from math import gcd
from splice_syndrome import correction


def residues(w,b):
    D = 2**len(w)-3**sum(w)
    assert D>0 and b>0 and b%2
    x = b*correction(w)
    y = x
    errors = []
    for p in w:
        assert y%2==p
        r = y%D
        errors.append(min(r,D-r))
        y = (3*y+b*D)//2 if p else y//2
    assert y==x
    assert (4*max(errors)<=D)==(x%D==0)
    return D,errors


def sharp(n,a,M):
    A,B = 3**a,2**n
    mid = [((j+1)*(a-2))//(n-6)-j*(a-2)//(n-6) for j in range(n-6)]
    u = [0,0,0,0,1]+mid+[1]
    v = [0,0,0,1,0]+mid+[1]
    w = u+v
    D = B*B-A*A
    C = correction(w)
    g = gcd(C,D)
    assert gcd(M,D)==1 and gcd(C,B+A)==1
    target = (B//2)*(B-A)
    assert target%g==0
    d = D//g
    b0 = (target//g)*pow(C//g,-1,d)%d
    b = b0+d*((1-b0)*pow(d,-1,2*M)%(2*M))
    assert b>0 and b%M==1 and b*C%D==target
    _,errors = residues(w,b)
    assert max(errors)==target
    assert [i for i,e in enumerate(errors) if 4*e>D]==[0,n]
    integral_b = d*pow(d,-1,2*M)
    assert integral_b%M==1 and max(residues(w,integral_b)[1])==0
    assert all(w!=w[i:]+w[:i] for i in range(1,len(w)) if len(w)%i==0)
    print("sharp",n,a,M,"peak",target/D,"translation bits",b.bit_length())


def probes():
    # An integer instance and a noninteger instance with the same four
    # positive answers, including a nonuniform choice of tolerances.
    w = [1]+[0]*15
    d = 2**16-3
    M = 2*3*5*7
    assert gcd(M,d)==1
    checks = [(0,4),(2,8),(5,5),(11,6)]
    seen = {}
    grid = 4*8*5*6
    # For this word C_0=1 and C_i=2^(16-i) for i>=1.
    rs = [correction(w[i:]+w[:i]) for i in range(len(w))]
    for h in range(grid+1):
        key = tuple(((h*rs[i])%d)*k//d for i,k in checks)
        if key in seen:
            shift = h-seen[key]
            break
        seen[key] = h
    else:
        raise AssertionError("no collision")
    for h in (0,shift):
        b = h+d*((1-h)*pow(d,-1,M)%M)
        _,errs = residues(w,b)
        assert b%M==1 and all(k*errs[i]<d for i,k in checks)
        assert (max(errs)>0)==(h!=0)
    print("adaptive-path collision",shift)


def main():
    count = 0
    for t in range(2,13):
        for w in product((0,1),repeat=t):
            if not sum(w) or 3**sum(w)>=2**t:
                continue
            for b in (1,5,13,35):
                residues(w,b)
                count += 1
    print("word and translation cases",count)
    for m in (1,2,5,10,100,1000):
        w = [1,0]*m+[0]
        D,E = residues(w,1)
        assert 1<=sum(4*e>D for e in E)<=11
        assert gcd(m,len(w))==1
    sharp(65,41,2**6*3**4)
    sharp(485,306,2**6*3**4*5*7*11*13)
    probes()


if __name__=="__main__":
    main()
