# Dumdum6: single-helper descents for row 314 own2/comp5 callers B=2098+2304t. Exact integers.
# cell: t = t0 + 2^p*3^q*k, k>=0.  n = a + b*k affine. T = shortcut step.
# usage: desc.py p q tcap_seconds out
import sys, time
p=int(sys.argv[1]); q=int(sys.argv[2]); cap=float(sys.argv[3]); out=sys.argv[4]
def orbit(a,b,maxn=200):
    o=[(a,b)]
    while b%2==0 and len(o)<maxn:
        if a%2==0: a,b=a//2,b//2
        else: a,b=(3*a+1)//2,3*b//2
        o.append((a,b))
    return o
def cls(a,b):
    # class of uniform row-314 family a+b*k, or None
    if a%288!=82 or b%288: return None
    h=(a-82)//288; s=b//288
    if s%32: return 'mixed'
    r=h%32
    if r%2==0: return 'o1'
    if r%8==7: return 'o25'
    if r%16==3: return 'o26'
    if r%8==5: return 'o3'
    if r%16==1: return 'o4'
    if r==9: return 'o5'
    return 'paid'
def guard_bad(a,b):
    h=(a-82)//288; s=b//288
    # uniform failure of the two dyadic guards
    return ((46+162*h)%64==0 and (162*s)%64==0) or ((56+216*h)%128==0 and (216*s)%128==0)
t_start=time.time(); P=(1<<p)*3**q
stats={'cells':0,'merged':0,'desc':0}; bycls={}
f=open(out,'w')
for t0 in range(P):
    if t0%4096==0:
        f.write('# progress %d/%d %s %s %.0fs\n'%(t0,P,stats,bycls,time.time()-t_start)); f.flush()
        if time.time()-t_start>cap: f.write('# TIMECAP\n'); break
    a=2098+2304*t0; b=2304*P
    stats['cells']+=1
    X=orbit(a,b); Y=orbit(9*a-1,9*b)
    SY={s:j for j,s in enumerate(Y)}
    m=[(i,SY[s]) for i,s in enumerate(X) if s in SY]
    if m:
        stats['merged']+=1; f.write('M %d %d %d\n'%(t0,m[0][0],m[0][1])); continue
    SX={s:i for i,s in enumerate(X)}
    found=None
    # (A) c on the orbit of B (or B's orbit point), descending, 9c-1 coalesces with Y
    cands=[]
    for i,(ca,cb) in enumerate(X[1:],1):
        if cb<b or (cb==b and ca<a): cands.append(('X',i,ca,cb))
    # (B) c=(y+1)/9 for y on orbit of 9B-1, c coalesces with X
    for j,(ya,yb) in enumerate(Y[1:],1):
        if (ya+1)%9==0 and yb%9==0:
            ca,cb=(ya+1)//9,yb//9
            if cb<b or (cb==b and ca<a): cands.append(('Y',j,ca,cb))
    for kind,i,ca,cb in cands:
        c=cls(ca,cb)
        if c is None or c in('mixed','paid') or ca<=0: continue
        if guard_bad(ca,cb): continue
        if kind=='X':
            Z=orbit(9*ca-1,9*cb); ok=any(s in SY for s in Z)
        else:
            Z=orbit(ca,cb); ok=any(s in SX for s in Z)
        if ok:
            found=(kind,i,ca,cb,c); break
    if found:
        stats['desc']+=1; bycls[found[4]]=bycls.get(found[4],0)+1
        f.write('D %d %s %d %d %d %s\n'%((t0,)+found))
f.write('# done %s %s %.0fs\n'%(stats,bycls,time.time()-t_start)); f.close()
