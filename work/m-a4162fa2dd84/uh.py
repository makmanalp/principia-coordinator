import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "row314-low"))
import lib314 as Lb
a=22; Gam=12; r81=Lb.r81_of(a); res=[]
for V in range(10, 61):
    K=V+2; mod=1<<K; row=[]
    for near in (True, False):
        w = (-pow(3**V,-1,4))%4 if near else pow(3**V,-1,4)
        nn = ((pow(2,V)*w-1)*pow(3**Gam,-1,mod))%mod
        r = next(nn+mod*s for s in range(81) if (nn+mod*s)%81==r81)
        L,U,B0,A = Lb.roots(a,r,K-1)
        row.append(len(Lb.helpers(U[0],U[1],B0,A)))
    res.append((V,row[0],row[1]))
print("V:(near U-helpers, far U-helpers)", " ".join(f"{V}:({x},{y})" for V,x,y in res))
