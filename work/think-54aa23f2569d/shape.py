# Which tower-jump instance P(y) <-> P(9y+2d) carries each failing callback; g-histogram of failing jumps. d=1091.
import sys
from collections import Counter
d=1091
def T(n): return n//2 if n%2==0 else (3*n+d)//2
def cyc(n):
    seen={};p=[];x=n
    while x not in seen: seen[x]=len(p);p.append(x);x=T(x)
    return min(p[seen[x]:])
def v3(c):
    g=0
    while c%3==0:c//=3;g+=1
    return g,c
for B in (881489,2138510,619886,71323742):
    a=[B];b=[9*B-d]
    for _ in range(40): a.append(T(a[-1]));b.append(T(b[-1]))
    hit=[(j,k,a[j]) for j in range(41) for k in range(41) if b[k]==9*a[j]+2*d]
    hit2=[(j,k,b[k]) for j in range(41) for k in range(41) if a[j]==9*b[k]+2*d]
    print('B',B,'cycles',cyc(B),cyc(9*B-d),'| T^k(9B-d) = 9 T^j(B) + 2d at (j,k,y):',hit[:3],'| reversed:',hit2[:3])
    for j,k,y in (hit+hit2)[:1]:
        g,w=v3(4*y+d); print('    y',y,'cycle',cyc(y),'-> 9y+2d',9*y+2*d,'cycle',cyc(9*y+2*d),'crest 4y+d =',4*y+d,'= 3^%d * %d'%(g,w))
N=3*10**6
lab={}
def L(n):
    path=[];x=n
    while x not in lab:
        path.append(x)
        if len(path)>20000: lab[x]=cyc(x);break
        x=T(x)
    c=lab[x]
    for y in path:
        if y<=10*N: lab[y]=c
    return c
for c0 in (11,77213,1091):
    x=c0
    while True:
        lab[x]=c0;x=T(x)
        if x==c0:break
H=Counter();tot=Counter();dirs=Counter()
for y in range(1,N):
    if y%d==0: continue
    g,_=v3(4*y+d); tot[min(g,6)]+=1
    a,b=L(y),L(9*y+2*d)
    if a!=b: H[min(g,6)]+=1; dirs[(a,b)]+=1
print('jumps y<%d: failing %d of %d; by direction (cycle y, cycle 9y+2d):'%(N,sum(H.values()),sum(tot.values())),dict(dirs))
for g in sorted(tot): print('   g=%s%d: failing %d of %d (%.2e)'%('>=' if g==6 else '',g,H[g],tot[g],H[g]/tot[g]))
