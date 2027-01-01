import math,sys,glob
beta=math.log2(3); p=1/beta; q=1-p
H=lambda t:-t*math.log2(t)-(1-t)*math.log2(1-t)
b=1-H(p)
F=lambda n:2**(-b*n)*(1+n)**-1.5
Ds=[2,4,8,16,5,7,11]
def parse(B):
    rows={}
    for line in open(f'out_B{B}.txt'):
        if not line.startswith('n '): continue
        parts=line.split('|'); head=parts[0].split()
        n=int(head[1]); s=int(head[3]); t=int(head[5])
        res={}
        for D,seg in zip(Ds,parts[1:]):
            tok=seg.split(); i=tok.index('s'); k=tok.index('t')
            res[D]=([int(x) for x in tok[i+1:k]],[int(x) for x in tok[k+1:]])
        rows[n]=(s,t,res)
    return rows
print('b=%.6f'%b)
for B in range(16,25):
    X=2**B; rows=parse(B)
    out=[]
    for n in [B-4,B-2,B,B+1,B+2]:
        if n not in rows: out.append('n%d:-'%n); continue
        s,t,res=rows[n]
        # worst relative deviation over z and D (only where expected per class >= 200)
        dev=0.0; devt=0.0
        for D in Ds:
            S,T=res[D]
            if s/D>=200: dev=max(dev,max(abs(c*D/s-1) for c in S))
            if t/D>=200: devt=max(devt,max(abs(c*D/t-1) for c in T))
        out.append('n%d: s/XF=%.3f t/XF=%.3f t/s=%.3f dz=%.3f,%.3f'%(n,s/(X*F(n)),t/(X*F(n)),t/s if s else 0,dev,devt))
    print('B',B,' | '.join(out))
print()
print('chi-square uniformity at B=24 (df=D-1); and all-odd vs all-even next-4 words (D=16, z=15 vs z=0)')
B=24; X=2**B; rows=parse(B)
for n in range(16,31,2):
    if n not in rows: continue
    s,t,res=rows[n]
    line=[]
    for D in Ds:
        S,T=res[D]
        cs=sum((c-s/D)**2/(s/D) for c in S); ct=sum((c-t/D)**2/(t/D) for c in T)
        line.append('D%d %.1f/%.1f'%(D,cs,ct))
    S16,T16=res[16]
    print('n%d s=%d t=%d s/XF=%.3f t/XF=%.3f |'%(n,s,t,s/(X*F(n)),t/(X*F(n))),' '.join(line),'| s z15/z0=%.3f t z15/z0=%.3f'%(S16[15]/S16[0],T16[15]/T16[0]))
print()
print('longer n at B=24 (beyond B): s/XF, t/XF')
for n in range(24,49,3):
    if n in rows:
        s,t,res=rows[n]; print(' n=%d (n/B=%.2f) s=%d s/XF=%.3f t=%d t/XF=%.3f'%(n,n/B,s,s/(X*F(n)),t,t/(X*F(n))))
print()
print('fixed n across B (source s/XF, target t/XF):')
for n in (16,18,20,22):
    print(' n=%d'%n, ' '.join('B%d:%.3f/%.3f'%(B2,parse(B2)[n][0]/(2**B2*F(n)),parse(B2)[n][1]/(2**B2*F(n))) for B2 in range(16,25) if n in parse(B2)))
print()
print('phase test at B=24: normalized counts vs t=[-n]_beta, n=14..40, sorted by phase')
B=24; X=2**B; rows=parse(B); L=[]
for n in range(14,41):
    if n in rows:
        s,t,res=rows[n]; ph=(-n)%beta; L.append((ph,n,s/(X*F(n)),t/(X*F(n)),t/s))
for ph,n,a,c,r in sorted(L): print(' t=%.3f n=%d src=%.3f tgt=%.3f tgt/src=%.3f'%(ph,n,a,c,r))
