import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
sys.setrecursionlimit(10000)
def mu(X):
    X=reduce(X)
    if not X: return Fr(0)
    if X[0][1]==1: return Fr(1)
    m0=X[0][1]; p=2 if m0%2==0 else 3
    tot=Fr(0)
    for a in range(p):
        Y=[]
        for r,m in X:
            if m%p==0:
                if r%p==a: Y.append(((r-a)//p,m//p))
            else: Y.append(((r-a)*pow(p,-1,m)%m if m>1 else 0,m))
        tot+=mu(Y)/p
    return tot
R=json.load(open('<repo>/work/jester7/shield.json'))
def classes_t(tC,tS):
    """for t=tC+tS*z: (footclasses in z, shieldclasses in z, per-gate info)"""
    F=[];Sh=[];info=[]
    for x in R:
        zc=solve(tC,tS,x['r'],x['m'])
        if not zc: continue
        z0,zm=zc; F.append(zc)
        s0=(tC+tS*z0-x['r'])//x['m']; ss=tS*zm//x['m']
        n=0
        for c0,cm,mb,tag in x['cheap']:
            w=solve(s0,ss,c0,cm)
            if w: Sh.append(((z0+zm*w[0])%(zm*w[1]),zm*w[1])); n+=1
        info.append((x['name'],x['idx'],zc,n))
    return F,Sh,info
def caller_form(C,S):
    """c=C+S z as 127-image caller: c=36658+82944 t"""
    g=gcd(S,82944)
    if (C-36658)%g: return None
    zc=solve(C,S,36658,82944)  # z = z0 + zm w
    z0,zm=zc
    tC=(C+S*z0-36658)//82944; tS=S*zm//82944
    F,Sh,info=classes_t(tC,tS)
    if not F: return None
    return Fr(1,zm)*mu(F), Fr(1,zm)*mu(Sh), info, zm
def shield_point(t):
    """exact pointwise: Shield(parent(226+512t)) by seed clause (value-based)"""
    Bp=65170+147456*t; hit=[]
    for x in R:
        if (t-x['r'])%x['m']: continue
        if Bp<x['C']: continue
        tau=(Bp-x['C'])//x['S']; b=x['fc']+x['fs']*tau
        s=(t-x['r'])//x['m']
        for c0,cm,mb,tag in x['cheap']:
            if (s-c0)%cm==0 and b>=mb: hit.append((x['name'],x['idx'],tag,mb))
    return hit
def foot_point(t):
    return [(x['name'],x['idx']) for x in R if (t-x['r'])%x['m']==0]
