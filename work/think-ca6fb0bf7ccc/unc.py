import sys,io,contextlib
e=int(sys.argv[1]); L=int(sys.argv[2]); D=int(sys.argv[3])
src=open('cover1.py').read().replace("log=open('cover1_e%d.log'%e,'w')","log=io.StringIO()")
sys.argv=['x',str(e),str(L)]
exec(src)
unc=[]
for r in range(3**D):
    cov=False
    for D2,s in balls.items():
        if D2<=D and (r%P3[D2]) in s: cov=True;break
    if not cov:
        # partially covered? count deeper balls inside
        unc.append(r)
def ratrec(r,m):
    best=None
    for q in range(1,300):
        if q%3==0: continue
        p=(r*q)%m
        if p>m//2: p-=m
        c=abs(p)*q
        if best is None or c<best[0]: best=(c,p,q)
    return best
print('e',e,'L',L,'depth',D,'balls not fully covered at this depth:',len(unc),'of',3**D)
for r in unc[:60]:
    c,p,q=ratrec(r,3**D)
    inside=sum(1 for D2,s in balls.items() if D2>D for x in s if x%P3[D]==r)
    print(r,'~ %d/%d'%(p,q) if c*c<3**D else '~ ?','deeper balls inside',inside)
