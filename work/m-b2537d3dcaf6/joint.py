import sys
sys.path.insert(0,sys.argv[1])
from fork import moves
def reach(start,u0,M,smax,limit=2000000):
    seen={start}; st=[start]; fin=[]
    while st:
        x0,s=st.pop()
        if x0>0 and 19*x0<u0 and 19*s<=M: fin.append((x0,s))
        for y0,t,l in moves(x0,s,u0,M):
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); st.append((y0,t))
            if len(seen)>limit: return seen,fin,False
    return seen,fin,True
smax=int(sys.argv[2]); bad=[]
for n in range(int(sys.argv[3]),int(sys.argv[4])+1):
    Mk=1<<n; k=(-34*pow(81,-1,Mk))%Mk; u0=59+144*k; M=144<<n; v0=199+486*k; sv=486<<n
    assert 27*u0==1+8*v0
    U,fu,eu=reach((u0,M),u0,M,smax); V,fv,ev=reach((v0,sv),u0,M,smax)
    meet=len(U&V)
    print(f"n={n} k0={k} |U|={len(U)} finU={len(fu)} exh={eu} |V|={len(V)} finV={len(fv)} exh={ev} meet={meet} v0+5 v2={( (v0+5)&-(v0+5)).bit_length()-1}",flush=True)
    if fu or fv or meet: bad.append(n)
print("cells with a finish or a meeting:",bad)
