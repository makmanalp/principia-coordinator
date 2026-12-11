# Lean-faithful test4 (TriplingFullHorizonResidual.test4), exact integers.  Bonehead5.
# test4 k = improved k || (forwardCheck B B && shortAncestor B (9B-1)) || pairSearch k || fullPair k,  B=10+144k
import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat import T, live_rows
sys.setrecursionlimit(100000)
K=196609
def log2(n): return n.bit_length()-1
def clock(B): return min(log2(B)+1, 64*(log2(log2(B))+8))
def forward(B,x):           # ResistantTwoBlockNative.forwardCheck: i in range(B.log2+2)
    for i in range(log2(B)+2):
        if 0<x and K*x<=B: return True
        x=T(x)
    return False
def bank(B,Z):              # TriplingExactWordDecision.bank: d,h in range((B+1).log2+1), atPair exact
    R=log2(B+1)+1
    for d in range(R):
        N=(Z<<d)+1; p=1
        for h in range(R):
            if N%p: break
            u=N//p; y=(u<<h)-1
            if u>0 and y>0 and K*y<=B: return True
            p*=3
    return False
def search(B,fuel,x,prune=True):   # TriplingShortAncestorResidual.search; sound prune against lim+1
    lim=B//K
    def rec(x,f):
        if 0<x<=lim: return True
        if f==0: return False
        if prune and x*2**f >= (lim+1)*3**f: return False   # after f inverse steps y > x(2/3)^f - 1 >= lim  => y>lim
        if x%3==2 and rec((2*x-1)//3,f-1): return True
        return rec(2*x,f-1)
    return rec(x,fuel)
def parts(B):
    f=log2(B)+1
    return dict(Fl=forward(B,B),Fu=forward(B,9*B-1),bl=bank(B,B),bu=bank(B,6*B-1),
                al=search(B,f,B),au=search(B,f,9*B-1),cl=search(B,clock(B),B),cu=search(B,clock(B),9*B-1))
def test4(B):
    p=parts(B)
    old=((p['Fl'] or p['bl']) and (p['Fu'] or p['bu'])) or (p['Fl'] and p['au']) or (p['cl'] and p['cu'])
    return old or (p['al'] and p['au']), old, p
def inS(c): return any(r[1] is None for r in live_rows(c))
if __name__=='__main__':
    # (a) prune soundness vs unpruned search on small B; (b) F6 members j<N
    import random
    random.seed(3); bad=0
    for _ in range(300):
        B=10+144*random.randrange(K*2//144, K*40//144)
        f=min(log2(B)+1,22)
        for x in (B,9*B-1):
            if search(B,f,x)!=search(B,f,x,False): bad+=1
    print('prune mismatches',bad)
    N=int(sys.argv[1]); st=dict(n=0,BS=0,CS=0,both=0,bothR4=0,bothOldRes=0); ex=[]
    for j in range(N):
        t=112019+3**11*j; B=(8192*t-34)//3; C=(2**25*t-331858)//3**9
        assert B%144==10 and C%144==10 and 0<C<B
        bS=inS(B); cS=inS(C); st['n']+=1; st['BS']+=bS; st['CS']+=cS
        if bS and cS:
            t4,old,p=test4(B); st['both']+=1; st['bothR4']+=(not t4); st['bothOldRes']+=(not old)
            ex.append((j,t,B,''.join(k for k in p if p[k])))
    print(st); print(ex)
