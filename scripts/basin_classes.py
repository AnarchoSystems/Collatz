#!/usr/bin/env python3
# D1 evidence: ancestors of m reach the progression x mod d exactly when the
# class of some x+dj in Z/b modulo <2,3> equals that of m (Invariants.class_run).
# Reverse BFS to depth 34. Prints the mismatch count per b (expected 0).
# Test a T_b analogue of uniform_time: for progression x mod d and target m,
# does some ancestor of m lie in the progression, whenever the mod-b class allows it?
import itertools, math
def classes(b):  # orbit classes of Z/b under multiplication by <2,3>
    G={1}; 
    while True:
        N={g*h%b for g in G for h in (2,3)}|G
        if N==G: break
        G=N
    cls={}
    for r in range(b):
        cls[r]=min(r*g%b for g in G)
    return cls,len(G)
def ancestors(b,m,depth,cap):
    lvl={m}; seen={m}
    for _ in range(depth):
        nxt=set()
        for y in lvl:
            for z in (2*y,):
                if z<cap: nxt.add(z)
            if (2*y-b)>0 and (2*y-b)%3==0 and ((2*y-b)//3)%2==1:
                nxt.add((2*y-b)//3)
        nxt-=seen; seen|=nxt; lvl=nxt
    return seen
for b in [1,5,7,23,25,35,47,71]:
    cls,g=classes(b)
    bad=0; tot=0
    for m in [1,2,4,5,7,8,10,11,13,14,16,17,19,20]:
        A=ancestors(b,m,34,10**30)
        for d in [5,7,11,13,23,25]:
            for x in range(d):
                compat=any(cls[(x+d*j)%b]==cls[m%b] for j in range(b))
                hit=any((y-x)%d==0 for y in A)
                tot+=1
                if hit!=compat: bad+=1; 
                if hit and not compat: print("VIOLATION",b,m,d,x)
    print(b,"|<2,3>| mod b =",g,"mismatch",bad,"of",tot)
