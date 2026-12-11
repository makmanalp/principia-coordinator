# Meet game with the Cheap7 site rule of ThreeCompanionSevenRank (one further K-lift of the caller class).
# Caller: row 224 height H, B = r + 2^a*9*z (z>=0).  Site n = e + 2^i 3^c z legal iff uniformly in z:
#   n in a Cheap7 class; if the class is the caller's (224,H): 2e<=r and 2*2^i3^c <= 2^a*9; else 2^i3^c <= 2^R*2^a*9 and e <= 2^R*r.
import sys, os, random, time
sys.path.insert(0,'<repo>/work/think-046038e8269f')
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
import meet
from meet import Game, rl, Lf
from split import classify
FORBID=set()
NINE=[1819,11035,57115,66331,93979,158491,167707,176923,241435]
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x): return (x & -x).bit_length()-1
def cheap7(b):   # Lean definition, concrete; returns class label or None
    if b%288==244 and (56+72*(b//288))%256!=0: return ('224',v2(56+72*(b//288)))
    if b%144==91 and (3*b-1)%128!=0 and b%82944!=11035 and b%248832 not in NINE: return ('303',v2(3*b-1))
    if b%288==82 and (46+162*(b//288))%64!=0 and (56+216*(b//288))%128!=0 and (3*b-278)%2**22!=0: return ('314',v2(46+162*(b//288)))
    return None
class G7(Game):
    def __init__(self,a,r,H,R,imax=None):
        self.a=a; self.c0=2; self.r0=r; self.M=(1<<a)*9; self.H=H; self.R=R
        self.use_wallet=False; self.imax=imax if imax else a+R
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        be=(1<<i)*3**c
        cl=classify(e,be)
        if cl is None or cl[:2] in FORBID: return False
        if cl[:2]==('224',self.H): return 2*e<=self.r0 and 2*be<=self.M
        return be<=(self.M<<self.R) and e<=(self.r0<<self.R)
def word(p): return ''.join(m for m,_,_ in p)
def replay(a,r,H,R,wB,w9,zs):
    """independent concrete check; returns list of site classes seen"""
    seen=set()
    for z in zs:
        B=r+(1<<a)*9*z
        assert cheap7(B)==('224',H)
        ends=[]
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
                    assert cl not in FORBID
                    if cl==('224',H): assert 2*n<=B
                    else: assert n<=(B<<R)
                    seen.add(cl)
                    if m=='U': x=9*x-1
                assert x>0
            ends.append(x)
        assert ends[0]==ends[1]
    return seen
def attempt(a,r,H,R,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,80000),(slack,maxn)):
        g=G7(a,r,H,R)
        res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    zs=list(range(64))+[random.getrandbits(k) for k in (20,64,300) for _ in range(5)]
    seen=replay(a,r,H,R,wB,w9,zs)
    return rl(res[1]),rl(res[2]),sorted(seen)
if __name__=="__main__":
    from fractions import Fraction
    H=int(sys.argv[1]); amax=int(sys.argv[2]); R=int(sys.argv[3]); maxn=int(sys.argv[4]); slack=float(sys.argv[5]); cap=float(sys.argv[6]); out=open(sys.argv[7],'a')
    for t in (sys.argv[8].split(',') if len(sys.argv)>8 else []):
        x,y=t.split(':'); FORBID.add((x,int(y)))
    a0=H+3-0; r=20+(1<<(H+2))
    # B=20+2^(H+2)*nu, nu odd, B=244 mod 288 <=> 2^(H+2)nu = 224 mod 288 ; class of nu mod 18 -> B mod 2^(H+3)*9
    nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0)
    r=20+(1<<(H+2))*nu; a0=H+3
    assert cheap7(r)==('224',H)
    t0=time.time(); openl=[(a0,r)]; cm=Fraction(0)
    for a in range(a0,amax+1):
        nxt=[]; nc=0
        for (aa,rr) in openl:
            if time.time()-t0>cap: nxt.append((aa,rr)); continue
            w=attempt(aa,rr,H,R,maxn,slack)
            if w is None: nxt.append((aa,rr))
            else:
                nc+=1; cm+=Fraction(1,2**(aa-a0))
                print("CLOSED",aa,rr,"|",w[0],"|",w[1],"|",w[2],file=out,flush=True)
        print(f"DEPTH a={a}: tried {len(openl)} closed {nc} open {len(nxt)} closed-share {float(cm):.6f} ({cm}) t={time.time()-t0:.0f}s",file=out,flush=True)
        if not nxt: print("WHOLE HEIGHT CLOSED",file=out,flush=True); break
        if time.time()-t0>cap or a==amax:
            for (aa,rr) in nxt: print("OPEN",aa,rr,file=out,flush=True)
            break
        openl=[(a+1,x) for (aa,rr) in nxt for x in (rr,rr+(1<<a)*9)]
    print("END",file=out,flush=True)
