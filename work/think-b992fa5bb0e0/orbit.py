# orbit helpers: n = T^i(B) with n = 1 mod 9, exact price W n < W B on the whole class
import sys,collections
sys.path.insert(0,'../think-046038e8269f'); sys.path.insert(0,'.')
from price import coef_form, coef, T
from delta import step, Fr
EXTRA=int(sys.argv[1])
def scan(name,r0,i0,h,J):
    # classes B = r mod 2^J (r = r0 mod 2^i0), B = rho mod 27
    tot=0; hit=collections.Counter(); states=collections.Counter()
    for hi in range(1<<(J-i0)):
        r=r0+(hi<<i0)
        for rho in (1,10,19):
            B0=r
            while B0%27!=rho: B0+=1<<J
            KB,ex=coef_form(J,3,B0)
            if not ex: continue
            tot+=1
            x=B0;o=0;k,d=2,Fr(-1);best=None
            for i in range(1,J-6):
                par=x&1; k,d=step(k,d,par); o+=par; x=T(x)
                if x%9!=1: continue
                Kn,_=coef_form(J-i,3+o,x)
                if Kn*3**(3+o)<=KB*27*2**i and Kn*x<KB*B0:
                    best=(i,k,str(d),x%1152,Kn); break
            if best: hit[best[0]]+=1; states[best]+=1
    print(name,"h",h,"classes",tot,"with orbit helper",sum(hit.values()),"share",round(sum(hit.values())/max(tot,1),4),dict(hit))
    for s,cn in states.most_common(4): print("    i,k,d,n mod 1152,Kn =",s,cn)
for h in range(3,14):
    # row 224 height h: B = 20 + 2^(h+2) mod 2^(h+3)
    scan("224",20+(1<<(h+2)),h+3,h,h+3+EXTRA)
