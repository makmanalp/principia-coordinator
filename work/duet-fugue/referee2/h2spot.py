# Duet Fugue: spot-check bought naturals of n-4dcf6ab669 by plain iteration of T (n/2, (3n+1)/2).
import re, random, sys
txt=open(sys.argv[1]).read()
blk=txt.split("```")[1]
rows=[tuple(l.split()) for l in blk.strip().splitlines()]
rows=[(int(v),int(u),int(t),k,int(d)) for v,u,t,k,d in rows]
print("rows:",len(rows), " sorted:",rows==sorted(rows), " least v:",rows[0][0], " max v < 4e9:", max(r[0] for r in rows)<4*10**9)
X=lambda v:665+729*v; Y=lambda v:5975+6561*v; O=lambda v:2098+2304*v
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def run(n,t):
    q=0
    for _ in range(t):
        if n%2: q+=1
        n=T(n)
    return n,q
# Fact 0 on a few v
for v in (0,1,7,1999):
    a,qa=run(O(v),8); b,qb=run(9*O(v)-1,8)
    assert (a,qa,b,qb)==(X(v),4,Y(v),4)
random.seed(1)
sample=[rows[0]]+random.sample(rows,40)+[r for r in rows if r[4]<=19][:14]
bad=0
for v,u,t,k,d in sample:
    x,qx=run(X(u),t); y,qy=run(Y(u),t)
    n=t+8; q=4+qx; qp=4+qy
    if k=='s': ok=(x,y)==(Y(v),X(v)) and q==qp+4; s=2**n*3**(8-q) if q<=8 else None; sv=2**n/3**(q-8); dep=q+2-8
    else: ok=(x,y)==(X(v),Y(v)) and q==qp; sv=2**n/3**(q-6); dep=q+2-6
    ok = ok and u<v and sv<=2304 and dep==d
    if not ok: bad+=1; print("FAIL",v,u,t,k,d,(x,y)==(Y(v),X(v)),(x,y)==(X(v),Y(v)),q,qp,sv,dep)
print("checked",len(sample),"rows; failures:",bad)
v,u,t,k,d=rows[0]; x,qx=run(X(u),t); y,qy=run(Y(u),t)
print("least row:",rows[0]," odd counts over t steps:",qx,qy," slope s=%.1f"%(2**(t+8)/3**(4+qx-8)))
