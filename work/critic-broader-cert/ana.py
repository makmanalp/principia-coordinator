# ana.py: read pat output files, print per label bit: marginals, pair correlations, max cell deviation from product law.
import sys, math
FORMS=['x','5x+1','7x-2','25x+3']
def ana(path, bits=None):
    L=open(path).read().split('\n')
    hdr=L[0]; N=None; meta=''
    for ln in L:
        if ln.startswith('N '): N=int(ln.split()[1]); meta=ln
    if N is None: print(path,'no data'); return
    print(hdr,"|",meta)
    for ln in L:
        if not ln.startswith('bit'): continue
        t=ln.split(); j=int(t[1]); cells=list(map(int,t[3:19])); dis=list(map(int,t[20:23]))
        if bits is not None and j not in bits: continue
        p=[sum(c for i,c in enumerate(cells) if (i>>g)&1)/N for g in range(4)]
        if min(p)==0 and max(p)==0: continue
        out='  bit %d  marg '%j+' '.join('%.4f'%q for q in p)
        cors=[]
        for g in range(4):
            for h in range(g+1,4):
                pgh=sum(c for i,c in enumerate(cells) if (i>>g)&1 and (i>>h)&1)/N
                den=math.sqrt(p[g]*(1-p[g])*p[h]*(1-p[h]))
                cors.append((pgh-p[g]*p[h])/den if den>0 else float('nan'))
        out+='  corr(01,02,03,12,13,23) '+' '.join('%+.4f'%c for c in cors)
        # max deviation of 16 cells from product of own marginals, and from common rho = p[0]
        md=0; md0=0
        for i,c in enumerate(cells):
            pr=1; pr0=1
            for g in range(4):
                pr*= p[g] if (i>>g)&1 else 1-p[g]
                pr0*= p[0] if (i>>g)&1 else 1-p[0]
            md=max(md,abs(c/N-pr)); md0=max(md0,abs(c/N-pr0))
        out+='  maxdev(own) %.4f maxdev(rho) %.4f'%(md,md0)
        out+='  disagree x|3x+1 %.4f x|x+1 %.4f 5x+1|15x+4 %.4f  (indep would be %.4f)  se %.4f'%(dis[0]/N,dis[1]/N,dis[2]/N,2*p[0]*(1-p[0]),1/math.sqrt(N))
        print(out)
for a in sys.argv[1:]:
    ana(a)
