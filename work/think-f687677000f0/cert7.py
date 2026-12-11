# Independent verifier for a Cheap7-rule split tree file (lines "CLOSED a r | wordB | word9 | classes", "OPEN a r").
# usage: cert7.py H R treefile [print]
# Checks: (1) leaves CLOSED+OPEN form an exact partition of the root cylinder B = r0 mod 2^a0*9;
# (2) each word replays affinely on forms e + 2^i 3^c z (all parities / divisibilities forced for every z>=0), both ends equal;
# (3) every site is uniformly in one Cheap7 class (exact valuation argument), not the caller class unless half size, ratio <= 2^R;
# (4) concrete replay with the Lean definition of Cheap7 on 150 cofactors.
import sys, random, itertools
from fractions import Fraction
sys.path.insert(0,"<repo>/work/think-f687677000f0")
from g7 import cheap7, T, v2, replay
def parse(w): return ''.join(t[0]*int(t[1:]) for t in w.split())
def uv(p,q):   # v2 of p+q*z for all z>=0, if uniform
    v=v2(p)
    return v if (q==0 or v2(q)>v) else None
def cls(e,be):
    """uniform Cheap7 class of n = e + be*z, by the Lean definition; None if not uniform/cheap"""
    if be%288==0 and e%288==244:
        k0,kq=e//288,be//288; v=uv(56+72*k0,72*kq)
        return ('224',v) if (v is not None and v<8) else None
    if be%144==0 and e%144==91:
        v=uv(3*e-1,3*be)
        if v is None or v>=7: return None
        # b%82944 != 11035 and not Nine(b): all excluded residues are 795 mod 1024 and 91 mod 144 => 3b-1 = 2^4*odd... require uniform non-membership
        import math
        g=math.gcd(be,248832)
        for bad in [1819,11035,57115,66331,93979,158491,167707,176923,241435]:
            if (e-bad)%g==0: return None
        g2=math.gcd(be,82944)
        if (e-11035)%g2==0: return None
        return ('303',v)
    if be%288==0 and e%288==82:
        h0,hq=e//288,be//288
        own=uv(46+162*h0,162*hq); comp=uv(56+216*h0,216*hq); sd=uv(3*e-278,3*be)
        if None in (own,comp,sd) or own>=6 or comp>=7 or sd>=22: return None
        return ('314',own,comp)
    return None
def affine(a,r,H,R,wB,w9):
    M=(1<<a)*9; sites=[]
    def go(s,word):
        i,c,e=s
        for m in word:
            if m=='F':
                assert i>=1
                if e%2==0: i,e=i-1,e//2
                else: i,c,e=i-1,c+1,(3*e+1)//2
            elif m=='E': i,e=i+1,2*e
            elif m=='O':
                assert c>=1 and e%3==2; i,c,e=i+1,c-1,(2*e-1)//3
                assert e%2==1 and i>=1      # odd for every z
            else:
                if m=='N':
                    assert c>=2 and e%9==8; c,e=c-2,(e+1)//9
                be=(1<<i)*3**c
                assert c>=2 and e%9==1
                cl=cls(e,be); assert cl is not None,("site not uniformly Cheap7",e,be)
                if cl==('224',H): assert 2*e<=r and 2*be<=M
                else: assert be<=(M<<R) and e<=(r<<R)
                sites.append((e,be,cl,Fraction(be,M)))
                if m=='U': c,e=c+2,9*e-1
            assert e>=1
        return (i,c,e)
    x=go((a,2,r),wB); y=go((a,4,9*r-1),w9); assert x==y
    return x,sites
if __name__=="__main__":
    H=int(sys.argv[1]); R=int(sys.argv[2]); f=sys.argv[3]; pr='print' in sys.argv[4:]
    import g7
    FB={(t.split(':')[0],int(t.split(':')[1])) for a_ in sys.argv[4:] if ':' in a_ for t in a_.split(',')}; g7.FORBID|=FB
    nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0); r0=20+(1<<(H+2))*nu; a0=H+3
    random.seed(11); meas=Fraction(0); om=Fraction(0); leaves=[]; classes={}; maxr=Fraction(0); nsite=0; maxw=0; opens=[]
    for l in open(f):
        p=l.split('|'); h=p[0].split()
        if h and h[0]=='OPEN':
            a,r=int(h[1]),int(h[2]); om+=Fraction(1,2**(a-a0)); leaves.append((a,r)); opens.append((a,r)); continue
        if not h or h[0]!='CLOSED': continue
        a,r=int(h[1]),int(h[2]); wB,w9=parse(p[1]),parse(p[2])
        assert r<(1<<a)*9 and r%((1<<a0)*9)==r0
        end,sites=affine(a,r,H,R,wB,w9)
        zs=list(range(100))+[random.getrandbits(k) for k in (30,64,200,700) for _ in range(12)]
        replay(a,r,H,R,wB,w9,zs)
        meas+=Fraction(1,2**(a-a0)); leaves.append((a,r)); nsite+=len(sites); maxw=max(maxw,len(wB)+len(w9))
        for (e,be,cl,ra) in sites:
            assert cl[:2] not in FB
            classes[cl[:2]]=classes.get(cl[:2],0)+1; maxr=max(maxr,ra)
        if pr:
            print(f"B = {r} + {(1<<a)*9}z  (k = {(r-244)//288} mod 2^{a-5}) | B: {p[1].strip()} | 9B-1: {p[2].strip()} | sites: "+"; ".join(f"{e}+{be}z {cl[0]} h{cl[1]}" for (e,be,cl,ra) in sites))
    # partition check: residues mod 2^a*9 pairwise incompatible and measures sum to 1
    for (a1,r1),(a2,r2) in itertools.combinations(leaves,2):
        m=(1<<min(a1,a2))*9; assert r1%m!=r2%m,"overlap"
    assert meas+om==1,(meas,om)
    print(f"# height {H}: {len(leaves)-len(opens)} closed leaves, closed measure {meas} = {float(meas):.6f}; open leaves {len(opens)} measure {om}; partition exact")
    print(f"# sites {nsite}, classes used {sorted(classes.items())}, max site/caller slope ratio {float(maxr):.4g} (2^{float(maxr).hex()}), longest word {maxw}")
    for (a,r) in opens: print(f"# OPEN B = {r} mod {(1<<a)*9}  (k = {(r-244)//288} mod 2^{a-5})")
