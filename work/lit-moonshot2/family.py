"""Shadow families near v*=1: classes v = 1 + 2^e m, m = m0 mod 2^j (m0 odd, so v_2(v-1)=e exactly).
For base e0 find helper chains (game2 'new' moves), then TRANSPORT each chain to other e of the same parity:
m0' = m0 * 3^(-(e'-e0)/2) mod 2^j (same crest class c = 3^(e/2+1) m mod 2^j), first clock shifted by e'-e0.
Exact replay by game2.verify.  Usage: family.py e0 J K"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from game2 import solve,verify
e0=int(sys.argv[1]); J=int(sys.argv[2]); K=int(sys.argv[3])
openm=[1]; tot=0; toth=0; fam=[]
for j in range(1,J+1):
    still=[]
    for m0 in openm:
        v0=1+(m0<<e0); p=e0+j
        r=solve(v0,p,K,'new',14,8)
        if r is None: still.append(m0); continue
        verify(v0,p,r); tot+=2.0**-(j-1)
        if len(r)>1: toth+=2.0**-(j-1); fam.append((j,m0,r))
    print(f"e0={e0} j={j} open {len(still)} closed share of branch {tot:.4f} helper share {toth:.4f}",flush=True)
    openm=still+[m+(1<<j) for m in still]
# transport
ok=0;bad=0;badlist=[]
for j,m0,r in fam:
    for e in list(range(e0-6,e0+41,2)):
        d=(e-e0)//2
        inv3=pow(3,-1,1<<j)
        m1=(m0*pow(inv3,d,1<<j))%(1<<j) if d>=0 else (m0*pow(3,-d,1<<j))%(1<<j)
        v0=1+(m1<<e); p=e+j
        r2=((r[0][0]+e-e0,r[0][1]),)+tuple(r[1:])
        try:
            verify(v0,p,r2,60); ok+=1
        except AssertionError as ex:
            bad+=1; badlist.append((j,m0,e))
print("families",len(fam),"transport ok",ok,"bad",bad)
from collections import Counter
print("bad by e:",sorted(Counter(e for _,_,e in badlist).items()))
for j,m0,r in fam[:12]: print(j,m0,r)
