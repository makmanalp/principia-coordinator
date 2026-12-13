"""Round 2. 'Names' of the node-cell pair.  On the node cell y=38+128t the pair at clock 7 is
(u,v) = (3v+2, v), v = 8+27t.  A caller c NAMES this pair if for some clock L:
   L- name: T^L(c) = 3v+2 and T^L(9c-1) = v      (automaton word of c from START ends in state (1,2,1))
   L+ name: T^L(c) = v    and T^L(9c-1) = 3v+2   (state (1,2,0))
as identities in t on a progression of t.  Then P(c)<->P(9c-1) is literally the same comparison
P(v)<->P(3v+2) as P(y)<->P(9y-1).  We list all names with word length <= LMAX, their size relative to
B = (4y-2)/3 = 50+ (512/3) t ... (B=82+288h form: t = (9h+1)/16*... not needed), and residues.
Stdlib, exact integers; every name is replayed on integers."""
import sys
from fractions import Fraction
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
LMAX=int(sys.argv[1]) if len(sys.argv)>1 else 16
def it(n,k):
    for _ in range(k): n=T(n)
    return n
# enumerate words with DFS carrying (state, odd count, constant k): T^L(c) = (3^o c + k)/2^L
res=[]
def dfs(st,L,o,k):
    if st==MERGE: return
    if st in ((1,2,1),(1,2,0)) and L>0: res.append((L,o,k,st))
    if L==LMAX: return
    dfs(step(st,0),L+1,o,k)
    dfs(step(st,1),L+1,o+1,3*k+2**L)
dfs(START,0,0,0)
print("words reaching a pump state, length <=",LMAX,":",len(res))
# name: c = (2^L * target - k)/3^o, target = 3v+2 (L-) or v (L+), v = 8+27t
out=[]
for L,o,k,st in res:
    # c(t) = (2^L*(a0+a1 t) - k)/3^o ; integrality: t in a class mod 3^j (j = max(0,o-3 or o-4))
    a0,a1 = (26,81) if st==(1,2,1) else (8,27)
    M=3**o
    # solve 2^L*(a0+a1 t) = k mod 3^o
    import math
    g=math.gcd(2**L*a1,M)
    rhs=(k-2**L*a0)%M
    if rhs%g: continue
    m2=M//g
    t0=(rhs//g*pow((2**L*a1//g)%m2,-1,m2))%m2 if m2>1 else 0
    # c on t=t0+m2*s : c = c0 + c1 s
    c0=(2**L*(a0+a1*t0)-k)//M; c1=2**L*a1*m2//M
    # ratio c/B as t->inf : B = (4y-2)/3, y=38+128t -> B slope 512/3 per t ; c slope per t = 2^L a1 /3^o
    ratio=Fraction(2**L*a1,3**o)/Fraction(512,3)
    out.append((ratio,L,o,st,t0,m2,c0,c1))
out.sort()
print("names with c/B < 1 (asymptotic slope ratio), smallest first:")
shown=0
for ratio,L,o,st,t0,m2,c0,c1 in out:
    if ratio>=1: break
    # replay on integers
    for s in (1,2,5,10**6+7,3**40+11):
        t=t0+m2*s; v=8+27*t; y=38+128*t; c=c0+c1*s
        assert c>0
        a,b=it(c,L),it(9*c-1,L)
        if st==(1,2,1): assert (a,b)==(3*v+2,v),(L,o,st)
        else: assert (a,b)==(v,3*v+2)
        assert it(y,7)==3*v+2 and it(9*y-1,7)==v
    shown+=1
    if shown<=14:
        print(f"  c/B={float(ratio):.4f} = 2^{L}*{'81' if st==(1,2,1) else '27'}*3/(512*3^{o})  L={L} odd={o} {'L-' if st==(1,2,1) else 'L+'}  t={t0} mod {m2}:  c = {c0} + {c1} s   (c mod 9 = {c0%9 if c1%9==0 else 'varies'}, c mod 288 = {c0%288 if c1%288==0 else 'varies'})")
print("total names with c/B<1:",shown," ; the caller's own name has ratio",float(Fraction(2**7*81,3**4)/Fraction(512,3))," (c=y) ")
# is y itself the smallest? names with ratio < y/B = 3/4
print("names smaller than y (ratio<0.75):",sum(1 for r in out if r[0]<Fraction(3,4)))
