import sys
sys.path.insert(0, "/tmp/claude-0/s/483879658275/scratchpad/j7")
from redrep import generate, primitive, ell
def maxsq(w):
    n=len(w); ww=w+w; best=0
    for L in range(1, n//2+1):
        for i in range(n):
            if ww[i:i+L]==ww[i+L:i+2*L]:
                best=L; break
    return best
nmax=int(sys.argv[1])
red=generate(nmax); bad=[]; tight=0; tot=0
for w in red:
    S=len(w)
    if S<3 or not primitive(w): continue
    tot+=1
    m=maxsq(w)
    if 3*m < S-1: bad.append((S,m,ell(w),w))
print("words",tot,"square-violations",len(bad))
for b in sorted(bad)[:15]: print(b)
