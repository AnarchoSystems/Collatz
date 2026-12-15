# Two simultaneous descents and many failures of a comparison

**Computer-assisted paper result.** No conjectural density inputs or Lean
certification. T halves evens and sends odd n to (3n+1)/2. A unit is
a positive integer prime to three. R means eventually hitting 1.

## Consequences

For **either** pair (a,b) = (3,9) or (5,7), every ordinary component
other than the component of 1 has the following property. Write x
for its least unit. Some odd unit v satisfies

    x ≤ v ≤ 2^20 x,   T^d(v) = T^l(x)    (d ≤ 20, l ≤ 50),
    T^i(av) < x,      T^j(bv) < x        (1 ≤ i,j ≤ 71).          (1)

The two clocks can differ. The two pairs may use different v.
All paths on the multiplied side run **forward**. This applies both
to cycles and to escaping components. As usual, ordinary components
use undirected edges {n,T(n)}, so two starts are in the same component
iff their forward paths meet. Every component contains a unit by
stripping powers of two and taking one odd step. T preserves units.

For example, set B(v) equal to the larger of the two minima through
time 71 on av and bv. Keep just odd units for which the minimum on v
through time 2 ceil(log₂ v) exceeds B(v) and is at least v/2^20.
Collatz is equivalent to eventual descent to at most B(v) on this
list alone. Indeed (1) gives a violation from every other component.
Conversely convergence gives that descent. The list has O(M^0.947)
entries per interval of M integers by the retained-start argument
in [interval compression §1](interval-compression.md): with n the least
even integer ≥ log₂ M, discard v ≤ n². Through 3n/2 the sum of the
log corrections log₂(1+1/(3T^j(v))) at odd steps is O(2^20 n/v).
Hence the odd count at every prefix h is at least
(h−20−o(1))/log₂ 3, sufficient for its fixed linear slack.

Taking x least among all competing units gives a failure of

    R(av) and R(bv) imply R(v),                                    (2)

since both smaller endpoints are units (even for 3v and 9v after
one step). Thus (2) also suffices on the list. Compare the single
243v test in [PR 202](https://github.com/AnarchoSystems/Collatz/pull/202).
For (5,7), [Lean Assurance Lab 343 §§2–3](https://rstation.ai/problems/collatz/papers/343)
already gives the unrestricted equivalence and transport to prescribed
progressions. Here we insist on direct forward drops on both arms,
and next quantify how many failures one failure would force.

## Simultaneous predecessors

For **each** odd unit w > 100000, there are Ω((X/w)^(1/63)) distinct
odd units q ≤ X, for X ≥ 2^500 w, for which q, 5q, 7q reach w, 5w, 7w
respectively at a common clock. In particular if Collatz fails,
the number of failures of (2) for (5,7) up to X is Ω(X^(1/63)).
So even o(X^(1/63)) exceptions would suffice. This last count concerns
all odd units, without the short minimum filter.

Use blocks with k odd steps at positions 0,s₁,...,s_{k−1} (zero based)
in S steps. Put s₀=0. The carry is

    c = Σ 3^(k−1−i) 2^s_i.

From w produce q=(2^S w−c)/3^k when integral and a unit, requiring
c,5c,7c all to be carries at this k and S. Each prescribed word really
occurs: modulo 2^S the affine numerator determines one input class,
and the prescribed word has one such class by parity lifting (adding
2^h flips the next parity after h fixed steps). Thus T^S(mq)=mw
for m=1,5,7. The depth-four carry 73 from paper 343 is one example.

The following Python 3 calculation takes k=4,5,6 and proper odd
positions at most 26. It excludes extensions of shorter selected
position tuples on the first arm. For each shape S runs from one
past the latest position on any arm through 500. Since c < 3^k 2^S
and 2^S ≥ 4·3^k, every child exceeds twice its parent. Eligibility
depends only on w modulo 2187. Each edge contributes a lower bound
in millionths for (3^k/2^S)^(1/63). Output is 14 and 1030464.

```python
from itertools import combinations
M=2187
mass=[0]*M
P=set()
for k in (4,5,6):
    D={sum(3**(k-1-i)*2**j for i,j in enumerate((0,)+s)):s
       for s in combinations(range(1,27),k-1)}
    for c in D:
        if 5*c not in D or 7*c not in D:continue
        if any(D[c][:j] in P for j in range(3,k-1)):continue
        P.add(D[c])
        start=1+max(D[m*c][-1] for m in (1,5,7))
        assert 2**start>=4*3**k
        for S in range(start,501):
            lo,hi=0,1000000
            while hi-lo>1:
                b=(lo+hi)//2
                if b**63*2**S<=1000000**63*3**k:lo=b
                else:hi=b
            for w in range(c*pow(2**S,-1,3**k)%3**k,M,3**k):
                if (2**S*w-c)%3**(k+1):mass[w]+=lo
print(len(P),min(mass[w] for w in range(M) if w%3))
```

A child determines the shape from its initial odd positions by the
prefix exclusion. S is the position of the next odd step since the
parent is odd. Thus the parent is unique, and strict growth gives a
tree with no repeated labels. Give a vertex y mass y^(−1/63).
The sum of child masses is at least the parent mass by the calculation.
Stop each branch on first exceeding X/2^500. All leaves are ≤ X,
and the leaf mass bound gives at least (X/(2^500 w))^(1/63) leaves.
For the failure count start at v in (1) for the least competing unit.
The labels on the three arms are preserved down the entire tree.

## Replay of (1)

Compile the C below using GCC with -O3 and -DMS=3,9 or -DMS=5,7.
The last nonempty levels are 50 and 48 respectively, each with
one cell. All starts through 100000 are checked separately.

At depth n, visit splits binary residues, adding a split into unit
residues modulo 2187 at n=25. A zero trit marker imposes no extra
condition. Every pruned cell passes certify, possibly on a larger
cell forgetting trits or high bits. A line represents A+Bz for all
integers z≥0, starting at the first representative above 100000.
Each shortcut checks constant parity. The checker verifies either
ordinary strict descent or the exact join and both strict drops
by coefficient comparison. When d=0 the join itself guarantees
unit status. At a least unit ordinary descent is impossible, and
the join forces v≥x, excluding time zero for either drop.

The search walks inverse branches from T^l(x), tracking
v=(2^d T^l(x)−c)/3^e. It uses unsigned modular arithmetic to suggest
parities and compares slopes in drops. These hints carry no proof
obligation: all accepted witnesses are recomputed with checked
arithmetic. The two separate clocks matter since an early drop may
be followed by a climb before the other arm drops.

```c
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef __uint128_t U;
#define ck(x) do { if(!(x)) {fprintf(stderr,"check %d\n",__LINE__);abort();} } while(0)
enum {MOD=2187, MAXN=56, HEIGHT=20};
typedef struct {U x; int r;} Cell;
static U pow3[78];
static int ms[]={MS,0};
static U add(U x,U y){U z;ck(!__builtin_add_overflow(x,y,&z));return z;}
static U mul(U x,U y){U z;ck(!__builtin_mul_overflow(x,y,&z));return z;}
typedef struct {U a,b;} Line; /* a+b*i */
static Line times(Line v,U m){return (Line){mul(v.a,m),mul(v.b,m)};}
static Line run(Line v,int n){
    while(n--){
        ck(!(v.b&1));
        if(v.a&1){v=times(v,3);v.a=add(v.a,1);}
        v.a/=2; v.b/=2;
    }
    return v;
}
/* Check a whole cylinder from scratch. l<0 means ordinary descent. */
static void certify(Cell w,int n,int l,int d,int e,int c){
    U m=(U)1<<n, r=w.x;
    ck(r<m && w.r>=0 && w.r<MOD);
    if(w.r){
        ck(w.r%3);
        int delta=(w.r+MOD-(int)(r%MOD))%MOD;
        for(int i=0;i<n;i++)delta=(delta+(delta%2)*MOD)/2;
        r+=m*delta; m*=MOD;
        ck(r<m && r%MOD==(U)w.r);
    }
    if(r<=100000)r+=m*((100000-r)/m+1);
    Line x={r,m}, y;
    if(l<0)y=run(x,n);
    else{
        ck(l<n && d>=0 && d<=20 && e>=0 && e<=6 && c>=0);
        Line u=run(x,l), v=times(u,(U)1<<d);
        ck(v.a>(U)c);
        v.a-=c;
        U den=1;for(int i=0;i<e;i++)den*=3;
        ck(v.a%den==0 && v.b%den==0);
        v.a/=den;v.b/=den;
        ck((v.a&1) && !(v.b&1));
        if(d>0)ck(v.a%3 && v.b%3==0);
        Line j=run(v,d);
        ck(j.a==u.a && j.b==u.b);
        ck(v.a<=mul(x.a,1u<<HEIGHT) && v.b<=mul(x.b,1u<<HEIGHT));
        for(int i=0;ms[i];i++){
            y=times(v,ms[i]);
            for(int j=0;j<d+n-l && !(y.a<x.a && y.b<=x.b);j++){
                y=run(y,1);

            }
            ck(y.a<x.a && y.b<=x.b);
        }
        return;
    }
    ck(y.a<x.a && y.b<=x.b);
}
static U step(U x){return x&1?(3*x+1)/2:x/2;}
/* Search only. Every positive answer is checked on exact lines. */
static int drops(U v,int a,int l,int d,int n,int s){
    U y=v*s;
    for(int i=l-d;i<=n;i++){
        if(i>=0 && a<=40 && s*pow3[a+6] < ((U)729<<i))return 1;
        a+=y&1;y=step(y);
    }
    return 0;
}
static int tree(Cell w,int n,int l,U v,int r,int mod,int a,int d,int e,int c){
    if((v&1) && (d || !w.r) && a<=40 && (pow3[a+6]<<d)<((U)729<<(l+HEIGHT))){
        int j=0;
        while(ms[j] && drops(v,a,l,d,n,ms[j]))j++;
        if(!ms[j]){
            certify(w,n,l,d,e,c);
            return 1;
        }
    }
    if(d==(n<22?12:n<32?17:20))return 0;
    if(mod>=9 && e<6 && r%3==2 && (2*r-1)%9){
        if(tree(w,n,l,(2*v-1)*((U)-1/3*2+1),(2*r-1)/3,mod/3,
                a-1,d+1,e+1,2*c+pow3[e]))return 1;
    }
    return tree(w,n,l,2*v,2*r%mod,mod,a,d+1,e,2*c);
}
static int solved(Cell w,int n){
    U x=w.x;int r=w.r,mod=r?MOD:1;
    if(!r && drops(x,0,0,0,n,1)){
        U y=x;int a=0;
        for(int i=1;i<=n;i++){
            a+=y&1;y=step(y);
            if(pow3[a]<((U)1<<i)){certify((Cell){w.x%((U)1<<i),0},i,-1,0,0,0);return 1;}
        }
    }
    for(int l=0,a=0;l<n;l++){
        if(tree(w,n,l,x,r,mod,a,0,0,0))return 1;
        if(x&1){
            a++;
            if(w.r && a==7)break;
            if(mod<MOD)mod*=3;
            r=(3*r+1)%mod;
        }
        r=(r+(r%2)*mod)/2;x=step(x);
    }
    return 0;
}
static int count[MAXN+1];
static void visit(Cell w,int n){
    if(solved((Cell){w.x,0},n))return;
    int lo=n==25?1:w.r,hi=n==25?MOD-1:w.r;
    for(int r=lo;r<=hi;r++){
        if(r && (r%3==0 || solved((Cell){w.x,r},n)))continue;
        ck(n<MAXN);
        count[n]++;
        visit((Cell){w.x,r},n+1);
        visit((Cell){w.x+((U)1<<n),r},n+1);
    }
}
int main(void){
    for(int i=1;i<=100000;i++){
        U x=i;
        for(int j=0;j<1000&&x!=1;j++){ck(x<((U)1<<120));x=step(x);}
        ck(x==1);
    }
    pow3[0]=1;for(int i=1;i<=77;i++)pow3[i]=pow3[i-1]*3;
    visit((Cell){0,0},1);
    visit((Cell){1,0},1);
    for(int i=1;i<=MAXN;i++)printf("%d %d\n",i,count[i]);
}
```
