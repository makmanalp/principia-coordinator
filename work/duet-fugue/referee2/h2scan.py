# Duet Fugue: independent scan of donors u < U for affordable aligned pair merges (any v), plain iteration.
import sys
U=int(sys.argv[1]); found=[]
for u in range(U):
    x=665+729*u; y=5975+6561*u; qx=qy=0; t=0
    while x>=665 and t<3000:
        if x&1: qx+=1; x=(3*x+1)>>1
        else: x>>=1
        if y&1: qy+=1; y=(3*y+1)>>1
        else: y>>=1
        t+=1
        if x%729==665 and y==9*x-10 and qx==qy:
            v=(x-665)//729; n=t+8; q=4+qx
            if 2**n*729<=2304*3**q: found.append((v,u,t,'l'))
        elif y%729==665 and x==9*y-10 and qx==qy+4:
            v=(y-665)//729; n=t+8; q=4+qx
            if 2**n*6561<=2304*3**q: found.append((v,u,t,'s'))
print("donors u <",U,": affordable merges",len(found),"; with v>=u:",sum(1 for f in found if f[0]>=u if True),"; least v:",min((f for f in found),default=None))
print("v<10295902 among them:",[f for f in found if f[0]<10295902])
