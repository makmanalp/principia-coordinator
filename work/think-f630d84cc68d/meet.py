# exact-integer sampling: row-0 members of S (B=10 mod 144, n=4B-1 stays >= n for size(n)+1 iterates),
# first equal-clock meeting T^j B = T^j(9B-1), and first meeting at any clocks.
import sys,random
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 5)
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if x<n: return False
        x=T(x)
    return True
N=int(sys.argv[1]); L=int(sys.argv[2]); CAP=6*L+400
got=0; eq=[]; anyc=[]; typeII=0; nomeet=0; hts=[]
while got<N:
    B=random.randrange(1<<L,1<<(L+1)); B+=(10-B)%144
    if B.bit_length()!=L+1 or not live(4*B-1): continue
    got+=1
    lo=[B]; up=[9*B-1]
    for k in range(CAP):
        lo.append(T(lo[-1])); up.append(T(up[-1]))
    # equal clock
    je=next((j for j in range(CAP+1) if lo[j]==up[j]),None)
    # any clocks: first by max(i,j)
    pos={}
    for i,v in enumerate(lo):
        if v not in pos: pos[v]=i
        if v==1: break
    best=None
    for j,v in enumerate(up):
        if v in pos:
            best=(pos[v],j,v); break
        if v==1: break
    if best is None: nomeet+=1; continue
    i,j,v=best
    anyc.append(max(i,j)); hts.append(v.bit_length()-(L+1))
    if i!=j: typeII+=1
    eq.append(je if je is not None else 10**9)
import statistics
print('L',L,'members',got,'nomeet(within cap)',nomeet,'unequal-clock first meetings',typeII)
for K in (10,15,20,25,30,35,40,50,60,80,100,L//2,L,2*L,4*L):
    print('  share with equal-clock meet by j<=%d: %.4f   any-clock max<=%d: %.4f'%(K,sum(e<=K for e in eq)/got,K,sum(a<=K for a in anyc)/got))
print('  min unequal-clock max(i,j):', min([a for a,e in zip(anyc,eq) if e!=a] or [None]),' 0.63*L=',0.63*L)
print('  median first-meet clock',statistics.median(anyc),'median meet height bits rel B',statistics.median(hts))
