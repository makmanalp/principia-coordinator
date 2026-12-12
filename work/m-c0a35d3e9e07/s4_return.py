# (a) symbolic (affine in j) descendants of c_j under node 16 + unchanged (II) menus + NEW leaf at b_j
# (b) return paths from the NEW helpers through the unchanged row-224 menus (I) and (II), j < JMAX
import sys; sys.path.insert(0,'<repo>/work/dingus17'); sys.path.insert(0,'<repo>/work/m-c0a35d3e9e07')
from graph import *
from math import gcd
from s3_verify import NEW, ALT, leaf_valid
B0,BS,C0,CS=1234,663552,3700,1990656
node16=[n for n in N if n['seed']==6 and n['period']==216][0]
def meetsfam(a,s,f0,fs): return (a-f0)%gcd(s,fs)==0
# (a)
forms=[(g[0],g[1]*16) for g in node16['gates']]   # u = 16 j
seen=set(); stack=[(f,1) for f in forms]; stops={}; bad=[]; maxd=0; nonuni=[]
while stack:
    (a,s),d=stack.pop()
    if (a,s) in seen: continue
    seen.add((a,s)); maxd=max(maxd,d)
    if (a,s)==(B0,BS):
        for f,q,bw in NEW: stack.append((f,d+1))
        continue
    if meetsfam(a,s,C0,CS): bad.append(('C',a,s,d)); continue
    if meetsfam(a,s,B0,BS): bad.append(('B',a,s,d)); continue
    if s%9216: nonuni.append((a,s)); continue
    k,ls=leaves_of(a)
    if k in('h3','h4','h5','h7','h8+','other'): stops[k]=stops.get(k,0)+1; continue
    if not ls: bad.append(('unpaid',a,s,d)); continue
    l,p=ls[0]
    if s%l['slope']: nonuni.append((a,s,l['slope'])); continue
    m=s//l['slope']
    for g in l['gates']: stack.append(((g[0]+g[1]*p,g[1]*m),d+1))
print('(a) affine descendants of c_j with NEW leaf at b_j:',len(seen),'forms, max depth',maxd,'stops',stops)
print('    forms meeting the B- or C-family again, or unpaid:',bad,' non-uniform in j:',nonuni)
# (b)
JMAX=int(sys.argv[1]) if len(sys.argv)>1 else 40; D=int(sys.argv[2]) if len(sys.argv)>2 else 4
def succ(x):
    k,ls=leaves_of(x); out=set()
    for l,p in ls: out|=set(helpers(l,p))     # all covering leaves/nodes (worst case over selections)
    return k,out
for name,gs in (('NEW',NEW),('ALT',ALT)):
    first={}
    for j in range(JMAX):
        b=B0+BS*j; c=3*b-2
        for gi,(f,q,bw) in enumerate(gs):
            h=f[0]+f[1]*j; front={h}; vis={h}; hit=None
            for d in range(1,D+1):
                nf=set()
                for x in front:
                    k,o=succ(x); nf|=o-vis
                vis|=nf; front=nf
                fam=[x for x in nf if (x>=B0 and (x-B0)%BS==0) or (x>=C0 and (x-C0)%CS==0)]
                if fam: hit=(d,(b in fam) or (c in fam),len(fam)); break
            first.setdefault((gi,hit),0); first[(gi,hit)]+=1
            if j==0: print('   ',name,'j=0 helper',h,kind(h),'payments',len(leaves_of(h)[1]),'first family return (depth, own pair?, count):',hit,'visited',len(vis))
    print('(b)',name,'j<%d depth<=%d: (gate index, first return) -> count'%(JMAX,D),first)
