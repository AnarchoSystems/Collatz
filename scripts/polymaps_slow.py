# Scan T(2k)=k, T(2k+1)=a2 k^2+a1 k+a0 (a2 in {2,4,6,8}, odd a1 in [-7,7], 0<=a0<16) for starts
# x<1500 that neither cycle nor exceed 10^150 within 6000 steps; print their odd parts.
# See Collatz/polymaps/COMPUTABILITY.md (Q1-prime).
import sys
CAP=10**150
res=[]
for a2 in [2,4,6,8]:
 for a1 in range(-7,8,2):
  for a0 in range(0,16):
   P=lambda k: a2*k*k+a1*k+a0
   if any(P(k)<0 for k in range(0,60)): continue
   unk=[]
   for x in range(1,1500):
     y=x; seen=set(); i=0
     while y<CAP and i<6000:
       if y in seen: break
       seen.add(y); y = y//2 if y%2==0 else P((y-1)//2); i+=1
     else:
       if y<CAP: unk.append(x)
   if unk:
     # odd parts of unk starts
     ods=sorted(set(u>>((u&-u).bit_length()-1) for u in unk))
     res.append((a2,a1,a0,len(unk),ods[:12]))
     print(a2,a1,a0,len(unk),ods[:12],flush=True)
