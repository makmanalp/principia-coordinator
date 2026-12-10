# Mirror the one-family certificate (descent.tsv: r h word) to negative n, i.e. to 3x-1 on m=-n.
# Letters as affine laws x = m k + d -> M k + D (valid for all integer k).
import sys, pickle
from collections import Counter
L={'H':(2,0,1,0),'D':(1,0,2,0),'O':(2,1,3,2),'I':(3,2,2,1),'G':(144,10,1296,89),'R':(1296,89,144,10),'A':(2,1,8,5),'J':(8,5,2,1)}
def run(r,h,w):
    a,s=4*r+3,4*h; gates=[]
    for ch in w:
        m,d,M,D=L[ch]
        assert a%m==d and s%m==0,(r,h,ch)
        k0,k1=(a-d)//m,s//m
        if ch in 'GR': gates.append((144*k0+10,144*k1))   # parent form c+e*j
        a,s=M*k0+D,M*k1
    return a,s,gates
rows=[l.split() for l in open(sys.argv[1])]
out=[]; cnt=Counter(); exc=[]; maxthr=0
for r,h,w in rows:
    r=int(r);h=int(h); assert r<h
    a,s,g=run(r,h,w)
    assert 0<a<4*r+3 and s<=4*h
    out.append((r,h,a,s,g))
    if s==4*h: cnt['translation s=4h']+=1; continue
    cnt['contracting']+=1
    # mirrored: m=4h i-4r-3, m'=s i-a, need 0<m'<m
    i=1; bad=[]
    while True:
        m=4*h*i-4*r-3; mp=s*i-a
        if 0<mp<m:
            # monotone afterwards? m-mp=(4h-s)i-(4r+3-a) increasing, mp increasing: yes
            break
        bad.append((m,mp)); i+=1
    if bad: exc.append((r,h,w,bad)); maxthr=max(maxthr,bad[-1][0])
print(cnt, 'rows with exceptions',len(exc),'largest exceptional m',maxthr)
E=sorted(set(m for e in exc for m,_ in e[3]))
print('exception count',len(E),'first',E[:40])
print('exceptions with mp<=0:',sum(1 for e in exc for m,mp in e[3] if mp<=0),' with mp>=m:',sum(1 for e in exc for m,mp in e[3] if mp>=m))
pickle.dump(out,open(sys.argv[2],'wb'))
tr=[(r,h,w) for r,h,w in rows if run(int(r),int(h),w)[1]==4*int(h)]
for r,h,w in tr[:8]: print('transl',r,h,w[:60],run(int(r),int(h),w)[:2])
