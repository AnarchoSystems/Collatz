# Sweep of quadratic odd branches T(2k+1) = a2 k^2 + a1 k + a0 (a2 even, a1 odd:
# 2-adic permutations, Terras property), T(2k) = k. Starts 1..2999, escape = above 10^80
# within 4000 steps. Prints cycle count and cycles with >= 2 odd elements. See obstructions/polymaps/POLYMAPS.md.
import itertools, sys
CAP=10**80
def run(P,x,maxsteps=4000):
  seen={}
  i=0
  while x<CAP and i<maxsteps:
    if x in seen:
      # extract cycle
      return ('cyc',x)
    seen[x]=i
    x = x//2 if x%2==0 else P((x-1)//2)
    i+=1
  return ('esc' if x>=CAP else 'unk', None)
def cycle_of(P,x):
  c=[x]; y = x//2 if x%2==0 else P((x-1)//2)
  while y!=x:
    c.append(y); y = y//2 if y%2==0 else P((y-1)//2)
  return c
res=[]
for a2 in [2,4,6]:
 for a1 in [-3,-1,1,3,5]:
  for a0 in range(0,8):
   P=lambda k,a2=a2,a1=a1,a0=a0: a2*k*k+a1*k+a0
   if any(P(k)<0 for k in range(0,50)): continue
   cycles={}
   esc=unk=0
   for x in range(1,3000):
     r,y=run(P,x)
     if r=='cyc':
       c=cycle_of(P,y); m=min(c); cycles[m]=c
     elif r=='esc': esc+=1
     else: unk+=1
   odds=[(m,len(c),sum(v%2 for v in c)) for m,c in sorted(cycles.items())]
   multi=[o for o in odds if o[2]>=2]
   res.append((a2,a1,a0,len(cycles),esc,unk,multi[:6]))
   print(a2,a1,a0,"cycles",len(cycles),"esc",esc,"unk",unk,"multi-odd",multi[:6],flush=True)
