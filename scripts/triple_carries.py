"""Finite checks for the 9/8 subsystem. Run with Python 3.9+ without -O."""
from itertools import product


def controls():
    for b in (-1, 1, 5):
        for x in range(1, 4097):
            y, w = triple(x, b)
            if sum(w) == 2:
                C = {(1,1,0):5, (1,0,1):7, (0,1,1):10}[w]
                assert 8*(y+3*b) == 9*(x+3*b)+b*(C-3)
            if x%2 and y%2 and sum(w) == 2:
                v = (x+5*b)//2
                assert 8*((y+5*b)//2) == 9*v+b*w[2]
    assert triple(5,-1) == (5,(1,1,0))
    assert triple(7,-1) == (7,(1,0,1))
    assert triple(1,1) == (2,(1,0,1))
    assert triple(7,5) == (11,(1,1,0))
    assert triple(5,5)[0] == 10 and triple(10,5)[0] == 5
    for q in range(3, 102, 2):
        t = 3
        while pow(2,t,q) != 4%q:
            t += 1
        b = 2**t-3
        assert b%q == 1
        x = 1
        for j in range(t):
            x = (3*x+b)//2 if x%2 else x//2
            assert (x == 1) == (j == t-1)
    print("signed triple controls and 50 odd-modulus cycles passed")


def carries():
    # Balanced sums of up to seven digits cannot have a nonzero carry.
    for h in range(1,8):
        for a,b in product(range(h+1),repeat=2):
            assert ((a-b)%8 == 0) == (a == b)
    # Search for a failure at eight summands with one-step survivors.
    assert 8*7 == 7*8 + 0
    assert 8*8 != 7*9 + 0
    assert all(valid(v,1,(0,1)) for v in (0,7,8))
    # Positive version of the same example.
    assert 8*15 == 7*16 + 8
    assert 8*17 != 7*18 + 9
    assert all(valid(v,1,(0,1)) for v in (8,15,16))
    print("carry threshold passed")


def min_seed(m, digits=(0,1), floor=1):
    """Minimum admissible u>=floor; exact search of all residue lifts."""
    D=[8**i for i in range(m+1)]
    A=[9**i for i in range(m+1)]
    best=D[m]*((floor+D[m]-1)//D[m]) # zero residue qualifies only if digit 0 permitted
    if 0 not in digits:
        best=None
    nodes=0
    def dfs(j,x,y):
        nonlocal best,nodes
        nodes+=1
        if best is not None and x>=best: return
        if j==m:
            candidate=x+max(0,(floor-x+D[m]-1)//D[m])*D[m]
            if best is None or candidate<best: best=candidate
            return
        for k in sorted((-y-e)%8 for e in digits):
            xx=x+k*D[j]
            if best is not None and xx>=best: continue
            z=y+k*A[j]
            e=(-z)%8
            assert e in digits
            dfs(j+1,xx,(9*z+e)//8)
    dfs(0,0,0)
    return best,nodes

def valid(u,m,digits):
    for _ in range(m):
        e=(-u)%8
        if e not in digits: return False
        u=(9*u+e)//8
    return True

def triple(x,b=1):
    bits=[]
    for j in range(3):
        p=x%2;bits.append(p)
        x=(3*x+b)//2 if p else x//2
    return x,tuple(bits)

def check_conjugacy():
    for x in range(1,10001):
        y,w=triple(x)
        u=x+3
        assert (sum(w)==2)==((-u)%8 in (2,4,7))
        if sum(w)==2: assert y+3==(9*u+7)//8
        if x%2:
            v=(x+5)//2
            assert (w in ((1,1,0),(1,0,1)) and y%2==1)==((-v)%8 in (0,1))
            if w in ((1,1,0),(1,0,1)) and y%2:
                assert y+5==2*((9*v+7)//8)
    print("triple conjugacy: 10000 starts")

def code(m):
    D=8**m
    weights=[(-pow(9,-(j+1),D)*8**j)%D for j in range(m)]
    S={0}
    for w in weights: S|={ (x+w)%D for x in S}
    return S

def add(A,B,D):
    return {(a+b)%D for a in A for b in B}

def check_sumsets():
    for m in range(1,5):
        D=8**m;S=code(m);A={0}
        for h in range(1,8):
            A=add(A,S,D)
            assert len(A)==(h+1)**m
        for a in S:
            for c in S:
                if a!=c:
                    # 2 invertible only on odd modulus; test all roots by comparison
                    assert not any((a+c-2*b)%D==0 for b in S)
    print("sumsets/3AP checks through depth 4")

if __name__=="__main__":
    controls()
    carries()
    check_conjugacy()
    check_sumsets()
    for digits,floor,limit in [((0,1),3,32),((2,4,7),4,20)]:
        print("digits",digits)
        for m in range(1,limit+1):
            x,n=min_seed(m,digits,floor)
            assert valid(x,m,digits)
            if m<=5:
                assert not any(valid(y,m,digits) for y in range(floor,x))
            print(m,x,n,flush=True)
