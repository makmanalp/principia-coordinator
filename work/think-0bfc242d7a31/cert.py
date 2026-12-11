# Whole-family certificate: every n = 3 mod 8 is D (generic smaller component member) or
# L (generic component member m = 7 mod 8 with n < m <= 2n-1).  Exact integers, paths replayed.
import sys
from collections import deque, Counter
from fractions import Fraction as F
A=int(sys.argv[1]); B=int(sys.argv[2]); DEPTH=int(sys.argv[3]); TREP=int(sys.argv[4]) if len(sys.argv)>4 else 0
M=2**A*3**B
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def classify(r):
    par={(r,M):None}; dq=deque([(r,M,0)]); L=None
    while dq:
        p,q,d=dq.popleft()
        if q<M and p<r: return 'D',(p,q),par
        if L is None and M<=q<=2*M and r<p<=2*r-1 and q%8==0 and p%8==7: L=(p,q)
        if d>=DEPTH: continue
        nx=[]
        if q%2==0:
            nx.append((p//2,q//2) if p%2==0 else ((3*p+1)//2,3*q//2))
        if q<=64*M:
            nx.append((2*p,2*q))
            if q%3==0 and (2*p-1)%3==0: nx.append(((2*p-1)//3,2*q//3))
        for s in nx:
            if s not in par: par[s]=(p,q); dq.append((s[0],s[1],d+1))
    return ('L',L,par) if L else ('U',None,par)
cnt=Counter(); forms=Counter(); U=[]; maxlen=0; checked=0
for r in range(3,M,8):
    c,w,par=classify(r); cnt[c]+=1
    if c=='U': U.append(r); continue
    a=F(w[1],M); forms[(c,a,w[0]-a*r)]+=1
    path=[w]
    while par[path[-1]] is not None: path.append(par[path[-1]])
    maxlen=max(maxlen,len(path)-1)
    for t in range(TREP):
        vals=[p+q*t for p,q in path]; n=r+M*t
        assert vals[-1]==n and all(v>0 for v in vals)
        for x,y in zip(vals,vals[1:]): assert T(x)==y or T(y)==x
        m=vals[0]
        if c=='D': assert m<n
        else:
            assert n<m<=2*n-1 and m%8==7
            u=(m+1)//8; assert 8*u-1==m and 0<4*u-1<n and n<=8*u-1 and 3*u<=128*(n+1)+19
        checked+=1
print('M=2^%d*3^%d depth %d: residues 3 mod 8: %d'%(A,B,DEPTH,sum(cnt.values())),dict(cnt),'max path',maxlen,'replays',checked)
print('U',U[:20])
for (c,a,b),k in sorted(forms.items(),key=lambda z:-z[1])[:14]: print(' ',c,'m = (%d n + %d)/%d'%(a.numerator, b*a.denominator, a.denominator),k)
