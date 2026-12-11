# Replays every gate of the hosted row-314 own-height certificates at the
# FINAL common rank Row314OwnThreeFourFive.weight (price below), and records
# helper classes and the price slack of each gate.
import re,sys
from fractions import Fraction as Fr
from collections import Counter,defaultdict
D='<repo>/work/one-rank/'
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
top=2**44; s45=2**30; c45=s45*top; s345=2**29; c345=s345*c45
def p45(b):
    if b%9216==2674: return c45
    if b%9437184==6010930: return s45*2917
    if b%4608==370: return s45
    return 1
def raised(b): return b%2304==1522 or b%4608==370 or b%9216==2674 or b%9437184==6010930
def pfinal(b): return s345*p45(b) if raised(b) else 1
def cls(C,S):
    out=set()
    for t in range(0,40):
        b=C+S*t; h=(b-82)//288
        out.add('o%dc%d'%(v2(46+162*h),min(v2(56+216*h),9)) + ('*' if raised(b) else ''))
    return out
pat=re.compile(r'leaf inv \(f:=⟨(\d+),(\d+)⟩\) \(clock:=(\d+)\)\s*\(gs:=\[(.*?)\]\)',re.S)
gpat=re.compile(r'⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩')
tot=0;bad=[];slack=[];hcls=Counter();ccls=Counter()
for fn in sys.argv[1:]:
    t=open(D+fn).read(); nleaf=0
    for m in pat.finditer(t):
        C,S=int(m[1]),int(m[2]); nleaf+=1
        for k in cls(C,S): ccls[(fn,k)]+=1
        for g in gpat.finditer(m[4]):
            c,s,clk=int(g[1]),int(g[2]),int(g[3]); tot+=1
            ts=range(0,64)
            cp=min(pfinal(C+S*x) for x in ts); hp=max(pfinal(c+s*x) for x in ts)
            ok = hp*c<cp*C and hp*s<=cp*S and S%(2**clk)==0 or s%(2**clk)==0
            ok = hp*c<cp*C and hp*s<=cp*S and s%(2**clk)==0
            if not ok: bad.append((fn,C,S,c,s,hp,cp))
            r=min(Fr(cp*C,hp*c),Fr(cp*S,hp*s) if s else Fr(10**30))
            slack.append((float(r),fn,C,S,c,s))
            for k in cls(c,s): hcls[k]+=1
    print(fn,'leaves',nleaf)
print('gates',tot,'failing at final rank',len(bad))
for b in bad[:10]: print(' FAIL',b)
print('caller classes',dict(Counter(k for (f,k) in ccls.elements())))
print('helper classes',dict(hcls))
slack.sort()
print('min slack (caller W / helper W):')
for s in slack[:8]: print('  %.4g'%s[0],s[1:])
# min slack per helper class and per file
per=defaultdict(lambda: 1e300)
for r,fn,C,S,c,s in slack:
    for k in cls(c,s): per[(k,fn)]=min(per[(k,fn)],r)
for k in sorted(per): print('  minslack helper=%s file=%s : %.4g'%(k[0],k[1],per[k]))
