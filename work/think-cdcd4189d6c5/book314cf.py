# Base-level gate-book game for row 224 heights 3,4 (Dimwit3). Exact integers.
# Caller B = r + 2^a*9*z. Site n = e + 2^i3^c z legal iff uniformly in z:
#   class in ALLOWED (224 h3/h4, plain 314 = Cheap7 314), and priced strictly below the caller:
#   wt(n)*slope <= 81*slope_B and wt(n)*e < 81*r   (81 = least caller coefficient; helper weights are upper bounds:
#   224: 128 ; 314: 16384 if own height 2, else 384)  -- coefficients of residueRank / ThreeSharedEndpointRank.W.
import sys, os, random, time
sys.path.insert(0,'<repo>/work/think-f687677000f0')
import g7
from g7 import G7, word, rl, cheap7, T, v2
from split import classify
from fractions import Fraction
RR=10
def wt_cl(cl):
    if cl[0]=='224': return 128
    return 16384 if cl[1]==2 else 384
def wt_n(n):
    if n%288==244: return 128 if (n//288)%12==9 else 81
    h=n//288; v=v2(46+162*h)
    return 16384 if v==2 else (384 if h%4==3 else 243)
ALLOWED_H=(3,4)
OWN_BELOW=(1,3,4,5)
OWN2_DESC=True  # 314 own height 2 (and >5): allowed only strictly descending at its base weight
class GB(G7):
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        be=(1<<i)*3**c
        cl=classify(e,be)
        if cl is None: return False
        if cl[0]=='303': return False
        if cl[0]=='224' and cl[1] not in ALLOWED_H: return False
        if cl[0]=='314':
            if cl[1] in OWN_BELOW: return be<=(self.M<<RR) and e<=(self.r0<<RR)
            if not OWN2_DESC: return False
        w=wt_cl(cl)
        return w*be<=81*self.M and w*e<81*self.r0
def replay(a,r,H,wB,w9,zs):
    seen=set(); mx=Fraction(0)
    for z in zs:
        B=r+(1<<a)*9*z
        assert cheap7(B)==('224',H)
        WB=wt_n(B)*B; ends=[]
        for x,w in ((B,wB),(9*B-1,w9)):
            for m in w:
                if m=='F': x=T(x)
                elif m=='E': x=2*x
                elif m=='O':
                    assert x%3==2; x=(2*x-1)//3; assert x%2==1
                else:
                    if m=='N':
                        assert x%9==8; x=(x+1)//9
                    n=x; cl=cheap7(n); assert cl is not None and n%9==1 and n>0,(m,n)
                    assert cl[0]=='314' or (cl[0]=='224' and cl[1] in ALLOWED_H),cl
                    if cl[0]=='314' and cl[1] in OWN_BELOW: assert n<=(B<<RR)
                    else: assert wt_n(n)*n<WB
                    mx=max(mx,Fraction(n,B)); seen.add(cl)
                    if m=='U': x=9*x-1
                assert x>0
            ends.append(x)
        assert ends[0]==ends[1]
    return seen,mx
ZOFF=0
def attempt(a,r,H,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,60000),(slack,maxn)):
        g=GB(a,r,H,0,imax=a+RR); g.c0=3; g.M=(1<<a)*27
        res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    zs=[3*z+ZOFF for z in range(64)]+[3*random.getrandbits(k)+ZOFF for k in (20,64,300) for _ in range(5)]
    seen,mx=replay(a,r,H,wB,w9,zs)
    return wB,w9,sorted(seen),float(mx)
def sample(H,a,N,maxn,slack,cap,out,seed=1):
    random.seed(seed)
    nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0)
    r=20+(1<<(H+2))*nu; a0=H+3; t0=time.time(); nc=0; nt=0; sites={}
    for _ in range(N):
        if time.time()-t0>cap: break
        rr=r+(1<<a0)*9*random.randrange(3*2**(a-a0)); nt+=1
        w=attempt(a,rr,H,maxn,slack)
        if w is not None:
            nc+=1
            for cl in w[2]: sites[cl]=sites.get(cl,0)+1
        print(f"SAMPLE a={a} H={H}: {nc}/{nt} closed t={time.time()-t0:.0f}s sites={sorted(sites.items())}",file=out,flush=True)
    print("END",file=out,flush=True)
if __name__=="__main__":
    if sys.argv[1]=='sample':
        sample(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]),float(sys.argv[6]),float(sys.argv[7]),open(sys.argv[8],'a')); sys.exit()
    H=int(sys.argv[1]); amax=int(sys.argv[2]); maxn=int(sys.argv[3]); slack=float(sys.argv[4]); cap=float(sys.argv[5]); out=open(sys.argv[6],'a')
    nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0)
    r=20+(1<<(H+2))*nu; a0=H+3
    assert cheap7(r)==('224',H)
    t0=time.time(); openl=[(a0,r+(1<<a0)*9*j) for j in range(3)]; cm=Fraction(0)
    for a in range(a0,amax+1):
        nxt=[]; nc=0
        for (aa,rr) in openl:
            if time.time()-t0>cap: nxt.append((aa,rr)); continue
            w=attempt(aa,rr,H,maxn,slack)
            if w is None: nxt.append((aa,rr))
            else:
                nc+=1; cm+=Fraction(1,3*2**(aa-a0))
                print("CLOSED",aa,rr,"|",w[0],"|",w[1],"|",w[2],"| maxratio %.4f"%w[3],file=out,flush=True)
        print(f"DEPTH a={a}: tried {len(openl)} closed {nc} open {len(nxt)} closed-share {float(cm):.6f} ({cm}) t={time.time()-t0:.0f}s",file=out,flush=True)
        if not nxt: print("WHOLE HEIGHT CLOSED",file=out,flush=True); break
        if time.time()-t0>cap or a==amax:
            for (aa,rr) in nxt: print("OPEN",aa,rr,file=out,flush=True)
            break
        openl=[(a+1,x) for (aa,rr) in nxt for x in (rr,rr+(1<<a)*27)]
    print("END",file=out,flush=True)
