"""Dingus101: tower-cell mergers with the lower arm climbing (anchor X=-1), upper arm = true orbit of
y=-(3^(s+1)+1) to its (s+1-e)-th even step, then the universal ending of n-88c4faaf83 (Lemma 3).
Exact integers, stdlib. usage: climb.py SMAX"""
import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def beta(W):
    b=0
    for p,c in enumerate(W):
        if c=='1': b=3*b+(1<<p)
    return b
def ending(z):
    P=[];Q=[]
    while z:
        p=(z&-z).bit_length()-1; y=3*z+(1<<p); q=(y&-y).bit_length()-1
        z=y-(1<<q); P.append(p); Q.append(q)
    l=Q[-1]+1; RP=['0']*l; RQ=['0']*l
    for p in P: RP[p]='1'
    for q in Q: RQ[q]='1'
    return ''.join(RP),''.join(RQ)
def cell(s,e):
    y=-(3**(s+1)+1); need=s+1-e; ev=0; v=[]
    while ev<need:
        if y%2==0: y//=2; ev+=1; v.append('0')
        else: y=(3*y+1)//2; v.append('1')
    Tt=len(v); z=-1-y; assert z>=1
    RP,RQ=ending(z)
    V=('1'*Tt if e==1 else '0'+'1'*(Tt-1))+RP
    return V,''.join(v)+RQ,Tt,z
def wclass(n,e,V):
    j=len(V); i=V.count('1'); m=1<<j
    X0=(-beta(V)*pow(3**i,-1,m))%m
    return ((X0-1-e)*pow(3**(n+e),-1,m))%m
def inE(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def minratio(Vp,h):
    """min over prefixes of log2(3^i'/2^t) (upper arm relative to Y0)"""
    import math
    L3=math.log2(3); cur=0.0; mn=0.0
    for c in Vp:
        cur+= (L3-1) if c=='1' else -1
        mn=min(mn,cur)
    return mn
if __name__=="__main__":
    SM=int(sys.argv[1]); rows=[]; fails=0; tot=0
    for s in range(5,SM+1):
        for e in (0,1):
            n=s-5; h=3+2*n+e
            V,Vp,Tt,z=cell(s,e); j=len(V); i=V.count('1'); ip=Vp.count('1')
            assert len(Vp)==j and i==ip+s, (s,e)
            assert beta(Vp)-beta(V)==(1+e)*3**i+3**ip, (s,e)
            w0=wclass(n,e,V); assert w0%2==1
            m2=1<<j; r3=(17*pow(2**h,-1,243))%243
            w=w0+m2*(((r3-w0)*pow(m2,-1,243))%243)
            ins=[]
            for rep in range(3):
                ww=w+rep*m2*243; k=(2**h*ww-17)//243; assert 243*k+17==2**h*ww
                B=10+144*k; a=B; b=9*B-1
                for _ in range(h+4+j): a=T(a); b=T(b)
                tot+=1
                if a!=b: fails+=1
                ins.append(inE(4*B-1))
            rows.append((h,j,Tt,z.bit_length(),ip,minratio(Vp,h),ins,w0,w.bit_length()))
    rows.sort()
    print("cells h=3..%d: %d members replayed, %d failures"%(rows[-1][0],tot,fails))
    for lo,hi in ((3,12),(13,30),(31,60),(61,120),(121,300),(301,600),(601,10**9)):
        R=[r for r in rows if lo<=r[0]<=hi]
        if R: print("h in [%d,%d]: cells %d, least member in S: %d, 2nd: %d, 3rd: %d; mean j/h %.3f, mean T/h %.3f, worst (minratio+0.585h) %.1f"%(lo,min(hi,rows[-1][0]),len(R),sum(r[6][0] for r in R),sum(r[6][1] for r in R),sum(r[6][2] for r in R),sum(r[1]/r[0] for r in R)/len(R),sum(r[2]/r[0] for r in R)/len(R),min(r[5]+0.585*r[0] for r in R)))
    for r in rows[:12]: print("h=%d j=%d T=%d bits(z)=%d i'=%d minlog=%.1f inS(first3)=%s w=%d mod 2^%d"%(r[0],r[1],r[2],r[3],r[4],r[5],r[6],r[7],r[1]))
    print("cells whose least member is NOT in S:",[r[0] for r in rows if not r[6][0]][:60])
