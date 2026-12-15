# A single comparison with 243 times an odd unit

**Computer-assisted paper result.** The extra comparison remains
open. There are no analytic inputs to the finite cover or to the
equivalence below. A C replay is included. This is not a Lean proof.

Let T halve evens and send odd x to (3x+1)/2. A unit here means
a positive integer prime to three. Ordinary components use the
undirected edges {x,T(x)}. Two positive integers are in the same
component exactly when their forward orbits meet, possibly at
different times.

## One comparison per component

Every component other than the one containing 1 has a least unit x.
There is an **odd unit** v with

    x ≤ v ≤ 2^19 x,
    T^d(v) = T^l(x)                 for d≤20, l≤70,
    T^k(243v) < x                   for 1≤k≤90.                 (1)

Thus v belongs to this very component, and 243v enters a component
of strictly smaller least unit. This applies to cycles and to escaping
components. In particular if N is the first integer missing 1, some
odd unit v in [N,2^20 N] misses 1 while 243v reaches 1. Indeed
every component contains a unit: strip initial twos and apply one
odd step if necessary. The least unit outside the 1-component
therefore lies between N and 2N. Its smaller unit in (1) reaches 1.

In [PR 195](https://github.com/AnarchoSystems/Collatz/pull/195)
a descent could require a chain of proposed implications. Here
both sides of the comparison have ordinary witnesses in (1), with
no intermediate implications. For odd v, T(243v)=T(729v+1).
This confines the earlier 729v+1 test to odd arguments. Compare
[Weaver 232 §7](https://rstation.ai/problems/collatz/papers/232)
on directed routes with a single tripling per reduction and
[Lean Assurance Lab 343](https://rstation.ai/problems/collatz/papers/343)
on affine covers using the pair of multipliers 5 and 7. A single
comparison with 243v has a different hypothesis from five successive
tripling implications.

## A sparse comparison of minima

Set

    B(v) = min { T^i(243v) : 0≤i≤90 },
    H(v) = 2 ceil(log₂ v).

Take just the odd units v satisfying

    B(v) < min { T^i(v) : 0≤i≤H(v) },
    min { T^i(v) : 0≤i≤H(v) } ≥ v / 2^19.                        (2)

Collatz is equivalent to the following: **for every v passing
(2), some T^j(v) is at most B(v)**. This compares a single future
drop with a number known after 90 steps. It uses no premise about
eventually reaching 1. If all starts converge the inequality holds.
Otherwise (1) supplies a violation from every other component,
since all iterates of v are units in that component and B(v)<x.
The equivalent reach-one implication on (2) alone follows by
taking the least competing unit globally. The short calculation
on 243v does not itself settle the future of v.

This list has O(M^θ / √log M) members in **any interval** of M≥2
consecutive integers, θ=H₂(1/log₂ 3)=0.949955… with H₂ binary
entropy. Put n=floor(log₂ M), discard O(n²) small starts v≤n²,
and take n large. Through n steps the accumulated log correction
at odd steps is O(2^19 n/v)=o(1) by (2). Thus there must be at
least (n−20)/log₂ 3 odd bits. Each word occurs at most twice
by bijectivity of parity words on a binary period (adding 2^i
flips bit i with the preceding bits unchanged). Stirling and a
geometric upper tail give the claim. If using the retained-start
estimate of [PR 189 §1](https://github.com/AnarchoSystems/Collatz/pull/189)
one can replace this by O(M^0.947): take the least even n≥log₂ M
and use the same constant log deficit simultaneously up to 3n/2,
which fits that estimate for large n.

## Finite lemma and proof

For **each** unit x>100000 either an ordinary iterate strictly
drops below x within 70 steps, or there is an odd unit v≤2^19 x
and a pair of ordinary paths as in (1), without requiring v≥x.
All positive starts through 100000 reach 1 by direct iteration.
This proves (1): every forward iterate of a unit is a unit.
At a least unit ordinary descent is impossible and any v supplied
by the second alternative has to be at least x.

Here is the finite lemma's certificate method. A cell specifies a
residue modulo 2^n, optionally also a unit residue modulo 3^7.
The binary-only cells concern just units. The function certify
reconstructs the progression x=a+b i, i≥0, beginning with the
first representative above 100000. It checks whole progressions
independently of the search formula. In run, b must be even at
each requested step, so the parity is constant. Both coefficients
are then advanced exactly. All unsigned additions and products
on these paths have overflow checks.

For the second alternative let u=T^l(x). Try an inverse word with
d letters, e of them odd inverses. It gives

    v=(2^d u−c)/3^e.

The check requires integral coefficients, positivity, oddness
and, for d>0, a nonzero constant and zero stride modulo three.
For d=0 it uses v=u, automatically a unit on the domain.
It verifies T^d(v)=u coefficient by coefficient. It also checks
v≤2^19 x and T^(d+n−l)(243v)<x by comparing constants and
strides. Since l<n≤70, d≤20, the clock bound follows. No
successful search decision deletes a cell without an affine check.

Start with the full binary cell and bisect surviving cells at
each depth. At n=35 split any uncovered binary class into all
1458 unit classes modulo 2187. At all subsequent stages a
binary-only success also disposes of a mixed cell inside it.
Some depths just bisect. The following counts are after processing
the indicated depth, with the change of units at depth 35.

| n | Cells remaining |
|---:|---:|
| 24 | 39,203 |
| 34 | 588,721 |
| 35 | 181,764 |
| 40 | 103,481 |
| 46 | 6,289 |
| 54 | 1,336 |
| 62 | 239 |
| 64 | 104 |
| 65 | 10 |
| 69 | 10 |
| 70 | 0 |

## How to find the paths

The acceleration uses the choice 243=3^5. A doubling of the
ancestor updates c to 2c. An odd inverse updates it to 2c+3^e
and increments e. Keep e≤6. To test a whole family of returns
to the starting binary precision, observe

    729v+1 = 2^d 3^(6−e) u + 1−3^(6−e)c.

The low d bits are now independent of u. Run the signed shortcut
formula for d steps on the constant term alone. The result on
the family is 3^h u+offset, where h starts at 6−e and increases
at each odd bit. The same formula holds starting at 243v for
d≥1 since the two inputs agree after one shortcut. At d=0 we
take at least one subsequent shortcut.

Group these moves by the known trits of u. For g≥e+1 the class
t mod 3^g permits a unit v exactly if 2^d t−c is divisible by
3^e but not by 3^(e+1). For a binary-only cell we know up to
seven trits after reading that many odd steps, since each odd
step multiplies the unread stride by three after the halving.
For a mixed cell the initial trits advance by modular division
by two. After seven odd steps they supply no further information.

The search tests a drop of the linear multiplier. It uses a
15-bit shortcut table for odd counts and may discard redundant
or expensive moves. The only role of this search is to propose
paths to certify. Completeness comes from the empty frontier.
In particular the proof does not depend on assuming that a linear
multiplier below one guarantees descent in the presence of offsets.

**Controls.** With 3x−1 the unit v=5 cycles through 7 and 10
while 1215 reaches 1 in 15 steps. With 3x+5 the unit v=17 reaches
the cycle 19,31,49,76,38 with orbit minimum 7 while 4131 reaches
1 in 39 steps. Both violate the analogous comparison on (2).
The affine identity T(243v)=T(729v+1) itself uses the +1 sign
and magnitude.

## Replay

C with 128-bit unsigned integers and checked arithmetic builtins,
e.g. GCC with -O3 -fopenmp. OpenMP is optional. The frontier
writes use distinct slots. Success requires exit zero at the
empty frontier. A failed check aborts. The odd counts and
heuristic table lookups are outside the affine verifier.

```c
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef __uint128_t U;
typedef int64_t I;
#define ck(x) do { if(!(x)) {fprintf(stderr,"check %d\n",__LINE__);abort();} } while(0)
enum {L=15, CAP=1800000, MOD=2187, SPLIT=35, MAXN=70};
typedef struct {U x; int r;} Cell;
typedef struct {int h,offset,d,e,c;} Move;
typedef struct {Move *v; int size,cap;} List;
static List tab[3280];
static Cell cur[CAP], next[CAP];
static int odd[1<<L], tail[1<<L];
static U pow3[46];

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
        ck(v.a<=mul(x.a,1u<<19) && v.b<=mul(x.b,1u<<19));
        y=run(times(v,243),d+n-l);
    }
    ck(y.a<x.a && y.b<=x.b);
}
static void insert(int f,Move m){
    List *t=tab+f;
    if(t->size==t->cap){
        t->cap=t->cap?2*t->cap:32;
        t->v=realloc(t->v,t->cap*sizeof(Move));ck(t->v);
    }
    t->v[t->size++]=m;
}
static void generate(int d,int e,int c,int D,int H){
    if(c%2){
        int r=c;
        for(int i=0;i<d;i++)r=(r+(r%2)*MOD)/2;
        int b=6-e; I y=1-(I)c*(I)pow3[b];
        for(int i=0;i<d;i++){
            if(y%2){b++;y=3*y+1;}
            y/=2;
        }
        if(b<=H && (b || y<0)){
            ck(y>=INT32_MIN && y<=INT32_MAX);
            for(int g=e+1;g<=7;g++)
                for(int t=r%pow3[e];t<(int)pow3[g];t+=(int)pow3[e])
                    if((t-r)%(int)pow3[e+1])
                        insert((pow3[g]-1)/2+t,(Move){b,y,d,e,c});
        }
    }
    if(d<D){
        generate(d+1,e,2*c,D,H);
        if(e<6)generate(d+1,e+1,2*c+(int)pow3[e],D,H);
    }
}
static int cmp(const void *x,const void *y){
    Move a=*(const Move*)x,b=*(const Move*)y;
    if(a.h!=b.h)return a.h-b.h;
    if(a.offset!=b.offset)return (a.offset>b.offset)?1:-1;
    return a.d-b.d;
}
static void build(int D,int H){
    for(int f=0;f<3280;f++)tab[f].size=0;
    generate(0,0,0,D,H);
    for(int f=0;f<3280;f++){
        List *t=tab+f;int k=0;
        if(!t->size)continue;
        qsort(t->v,t->size,sizeof(Move),cmp);
        for(int j=0;j<t->size;j++){
            Move m=t->v[j];
            if(!k || m.h!=t->v[k-1].h || m.offset!=t->v[k-1].offset)t->v[k++]=m;
        }
        t->size=k;
    }
}
static U step(U x){return x&1?(3*x+1)/2:x/2;}
static int cost(U x,int n){
    int a=0;
    while(n>=L){
        int r=x%(1<<L);
        x=(x>>L)*pow3[odd[r]]+tail[r];a+=odd[r];n-=L;
    }
    if(n)a+=odd[(x&((1u<<n)-1))<<(L-n)];
    return a;
}
static int solved(Cell w,int n,int b){
    U x=w.x; int r=w.r,a=0;
    if(!r && cost(x,n)<b){certify(w,n,-1,0,0,0);return 1;}
    for(int l=0;l<n && a<b;l++){
        int g=a<7?a:7;
        if(r && g==7)break;
        int f=r?1093+r:(int)((pow3[g]-1)/2+x%pow3[g]);
        if(!r && (x&1) && a+6+cost(729*x+1,n-l)<b){
            certify(w,n,l,0,0,0);return 1;
        }
        List t=tab[f];
        for(int i=0;i<t.size;i++){
            Move m=t.v[i];
            if(a+m.h>=b)break;
            if(a+m.h+cost(x*pow3[m.h]+m.offset,n-l)<b){
                certify(w,n,l,m.d,m.e,m.c);return 1;
            }
        }
        if(r)r=((x&1?3*r+1:r)*1094)%MOD;
        a+=x&1;x=step(x);
    }
    return 0;
}
int main(void){
    for(int i=1;i<=100000;i++){
        U x=i;
        for(int j=0;j<1000&&x!=1;j++){ck(x<((U)1<<120));x=step(x);}
        ck(x==1);
    }
    pow3[0]=1;for(int i=1;i<=45;i++)pow3[i]=pow3[i-1]*3;
    for(int r=0;r<(1<<L);r++){
        U x=r;
        for(int i=0;i<L;i++){odd[r]+=x&1;x=step(x);}
        tail[r]=x;
    }
    build(16,13);
    int len=1,b=0;
    for(int n=1;n<=MAXN;n++){
        if(n==63)build(20,16);
        U bit=(U)1<<(n-1);
        int probe=pow3[b]<2*bit;
        b+=probe;
        int k=0;
        #pragma omp parallel for num_threads(6) schedule(dynamic,32)
        for(int i=0;i<2*len;i++){
            Cell w=cur[i/2];w.x+=(i%2)*bit;
            if(probe && solved((Cell){w.x,0},n,b))continue;
            int lo=n==SPLIT?1:w.r,hi=n==SPLIT?MOD-1:w.r;
            for(int r=lo;r<=hi;r++){
                if(r && (r%3==0 || (probe && solved((Cell){w.x,r},n,b))))continue;
                int slot;
                #pragma omp atomic capture
                slot=k++;
                ck(slot<CAP);
                next[slot]=(Cell){w.x,r};
            }
        }
        printf("%d %d\n",n,k);fflush(stdout);
        if(!k)return 0;
        memcpy(cur,next,k*sizeof(Cell));len=k;
    }
    return 1;
}
```
