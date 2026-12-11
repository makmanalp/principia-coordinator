# exact-integer replay of Row314FootOne.Book (definitions transcribed from the Lean source)
import json,sys,re
from math import gcd
GR=json.load(open('grades.json'))
def grade(q): return GR[q%729]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def sslope(j,c):  # shortcutSlope j c = 3^(odd steps)
    o=0
    for _ in range(j):
        o+=c%2; c=T(c)
    return 3**o
def it(j,c):
    for _ in range(j): c=T(c)
    return c
def endpoint(f,j): return (it(j,f[0]), sslope(j,f[0])*(f[1]//2**j))
def upper(f): return (9*f[0]-1,9*f[1])
def avoids(a,b,m,r): g=gcd(b,m); return a%g!=r%g
def safe(f):
    c,s=f
    return ((c%288==244 and s%288==0 and avoids(c,s,1024,20)) or
      (c%144==91 and s%144==0 and avoids(3*c,3*s,64,1) and avoids(c,s,82944,11035) and all(avoids(c,s,248832,r) for r in [1819,11035,57115,66331,93979,158491,167707,176923,241435])) or
      (c%288==82 and s%288==0 and 278<=3*c and avoids(9*c,9*s,1024,2) and avoids(3*c,3*s,512,22) and avoids(3*c,3*s,4194304,278)))
def lowform(f):
    c,s=f
    return avoids(c,s,2304,1522) and avoids(c,s,4608,370) and avoids(c,s,9216,2674) and avoids(c,s,9437184,6010930)
def factor(k): return 2**(96+32*min(15,k))
def idx(b): return ((b%419904)-82)//576
def table(f,d,p,exact):
    if not (0<p and f[1]*p%419904==0): return False
    for i in range(p):
        v=f[0]+f[1]*i
        if v%576==82:
            g=grade(idx(v))
            if (g!=d) if exact else (g>d): return False
    return True
def cap(r):
    (c,s),j,bw,deg,per=r
    return 2**30*2**64 if avoids(c,s,576,82) else factor(deg)
def admissible(f,d,r):
    g=(r[0]); c,s=g
    return (safe(g) and c%288==82 and s%288==0 and lowform(g) and (avoids(c,s,576,82) or table(g,r[3],r[4],False))
        and cap(r)*c<factor(d)*f[0] and cap(r)*s<=factor(d)*f[1])
def entry(r):
    f,j,bw=r[0],r[1],r[2]; return endpoint(upper(f) if bw else f,j)
def exit_(r):
    f,j,bw=r[0],r[1],r[2]; return endpoint(f if bw else upper(f),j)
def legal(f,clock,rs):
    if not (0<f[0] and f[1]%2**clock==0): return False
    if not all(0<r[0][0] and r[0][1]%2**r[1]==0 for r in rs): return False
    x=endpoint(f,clock)
    for r in rs:
        if x!=entry(r): return False
        x=exit_(r)
    return x==endpoint(upper(f),clock)
def book(f,clock,d,p,rs):
    return (f[0]%576==82 and f[1]%576==0) and table(f,d,p,True) and legal(f,clock,rs) and all(admissible(f,d,r) for r in rs)
def parse(line):
    return [((int(a),int(b)),int(j),bw=='true',int(d),int(p)) for a,b,j,bw,d,p in re.findall(r'⟨⟨⟨(\d+),(\d+)⟩,(\d+),(true|false)⟩,(\d+),(\d+)⟩',line)]
def lean(rs): return '['+','.join('⟨⟨⟨%d,%d⟩,%d,%s⟩,%d,%d⟩'%(c,s,j,'true' if bw else 'false',d,p) for (c,s),j,bw,d,p in rs)+']'
if __name__=='__main__':
    # self-test on all landed lists
    import glob
    defs={}
    for fn in glob.glob('../g20/lean/*.lean'):
        t=open(fn,errors='replace').read()
        if 'List Ticket' not in t: continue
        for m in re.finditer(r'^def (\S+) : List Ticket := (\[.*\])\s*$',t,re.M): defs[m.group(1)]=parse(m.group(2))
    n=ok=0
    for l in open('checks.txt'):
        m=re.match(r'theorem \S+ : Book grade ⟨(\d+),(\d+)⟩ (\d+) (\d+) (\d+) (\S+)',l)
        f=(int(m.group(1)),int(m.group(2))); nm=m.group(6)
        if nm not in defs: continue
        n+=1; ok+=book(f,int(m.group(3)),int(m.group(4)),int(m.group(5)),defs[nm])
    print('landed lists replayed',n,'pass',ok)
