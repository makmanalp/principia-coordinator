import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def flow(x):
    n=e=0
    while x not in (-1,-5,-17):
        if x%2: e+=1
        x=T(x); n+=1
    return x,n,e
best={}
for k in range(1,int(sys.argv[1])+1):
    u=1346-2187*k
    c1,n,e=flow(u)
    if c1!=-1: continue
    c2,n2,e2=flow(3*u+2)
    if c2!=-1: continue
    d=(e2+1-n2)-(e-n); m0=max(n,n2); G0=e+7+m0-n
    lo=min(G0,G0+d)  # lowest grade touched
    if abs(d)<=12 and d!=0 and (d not in best or lo>best[d][0] and False or (d in best and G0<best[d][1]) or d not in best):
        best[d]=(lo,G0,u,n,e,n2,e2)
for d in sorted(best): print(d,best[d])
