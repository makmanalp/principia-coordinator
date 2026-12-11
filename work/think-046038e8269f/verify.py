# Exact replay of a two-sided word on a cylinder B = 2^a*9*z + r0 (z>=0).  Independent of meet.py's legality code:
# every site price is the exact W from price.coef on concrete integers, and the affine side is rechecked from scratch.
import sys, os, random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from price import *
def parse(w): return ''.join(t[0]*int(t[1:]) for t in w.split())
C0=2
def r0_of(D,a,res9=1):
    r=(-D)%(1<<a)
    while r%(3**C0)!=res9: r+=1<<a
    return r
def run(x,word,B,sites):
    WB=W(B)
    for m in word:
        if m=='F': x=T(x)
        elif m=='E': y=2*x; assert T(y)==x; x=y
        elif m=='O':
            assert x%3==2; y=(2*x-1)//3; assert y%2==1 and T(y)==x; x=y
        elif m=='N':
            assert x%81==8; n=(x+1)//9; assert n%9==1 and n>0 and W(n)<WB,("site",n%1152,coef(n)); sites.append(n); x=n
        elif m=='U':
            assert x%9==1 and x>0 and W(x)<WB,("site",x%1152,coef(x)); sites.append(x); x=9*x-1
        else: raise ValueError(m)
        assert x>0
    return x
def concrete(D,a,wB,w9,z,mode,res9=1):
    B=(1<<a)*3**C0*z+r0_of(D,a,res9); s=[]
    x=run(B,wB,B,s); y=run(9*B-1,w9,B,s)
    if mode=='meet': assert x==y,"ends differ"
    else: assert FEE*x<=W(B) and FEE*y<=W(B) and RATE*(10+288*((196609*x-11)//288))<W(B)
    return B,s
def affine(D,a,wB,w9,mode,res9=1):
    """symbolic: forms (i,c,e); returns ends and site forms with (coefficient K used, residue mod 1152)."""
    r0=r0_of(D,a,res9); M=(1<<a)*3**C0
    tar,ex=coef_form(a,C0,r0); assert ex
    out=[]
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
            elif m in 'NU':
                if m=='N':
                    assert c>=4 and e%81==8; c,e=c-2,(e+1)//9
                assert c>=2 and e%9==1
                K,exact=coef_form(i,c,e)
                assert K*(1<<i)*3**c<=tar*M and K*e<tar*r0,"site price"
                out.append((m,i,c,e,K,e%1152,exact))
                if m=='U': c,e=c+2,9*e-1
            assert e>=1
        return (i,c,e)
    x=go((a,C0,r0),wB); y=go((a,C0+2,9*r0-1),w9)
    if mode=='meet': assert x==y
    else:
        for (i,c,e) in (x,y): assert FEE*(1<<i)*3**c<=tar*M and FEE*e<=tar*r0
    return r0,tar,x,y,out
if __name__=="__main__":
    if sys.argv[1]=='224': C0=3
    D={'303':D303,'314':D314,'224':D224}[sys.argv[1]]; a=int(sys.argv[2]); mode=sys.argv[3]
    wB=parse(sys.argv[4]); w9=parse(sys.argv[5]); res9=int(sys.argv[6]) if len(sys.argv)>6 else 1
    r0,tar,x,y,sites=affine(D,a,wB,w9,mode,res9)
    print(f"a={a} r0 mod 1152={r0%1152} tariff={tar} mode={mode}: affine OK; end B-side 2^{x[0]}*3^{x[1]}*z+e; {len(sites)} sites")
    for s in sites: print("   site",s[0],f"2^{s[1]}*3^{s[2]}*z+e  price coef",s[4],"n mod 1152 =",s[5],"exact" if s[6] else "bound")
    random.seed(3); zs=list(range(0,300))+[random.getrandbits(k) for k in (20,64,200,700) for _ in range(40)]
    for z in zs: concrete(D,a,wB,w9,z,mode,res9)
    print("   concrete replay OK on",len(zs),"cofactors z (exact W at every site, both ends equal)" )
