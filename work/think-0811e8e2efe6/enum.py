# Deterministic part: all vertices of B's ordinary component (fixed-word, affine in X) with
# X-depth <= 14 and slope <= C1, on the cylinder X = X0 mod 3^14.
# vertex v = (2^x 3^u X + G)/3^b, normalized: b==0 or u==0.
import sys, pickle
from fractions import Fraction as F
X0=3378688; M14=3**14
C1=F(2**int(sys.argv[1]))
def slope(x,u,b): return F(2)**x*F(3)**(u-b)
# B orbit
orb=[]; x,u,G=4,2,-134
while True:
    orb.append((x,u,0,G))
    if len(orb)>40 and min(slope(*o[:3]) for o in orb[-11:])>C1: break
    if G%2==0: x-=1; G//=2
    else: x-=1; u+=1; G=(3*G+1)//2
# mfwd for orbit points: min slope of strictly later points
sl=[slope(*o[:3]) for o in orb]
L=len(orb); mf=[None]*L
for i in range(L-12): mf[i]=min(sl[i+1:i+12])
verts={}  # key -> (slope, mfwd)
stack=[]
for i in range(L-12):
    verts[orb[i]]=(sl[i],mf[i]); stack.append(orb[i])
def valid_I(x,u,b,G):
    # returns child key or None ; child X-depth must be <=14
    if b==0 and u>=1:
        if (2*G-1)%3: return None
        return (x+1,u-1,0,(2*G-1)//3)
    nb=b+1
    if nb>14: return None
    G2=2*G-3**b
    m=3**nb
    if (pow(2,x+1,m)*X0+G2)%m: return None
    return (x+1,0,nb,G2)
while stack:
    k=stack.pop(); x,u,b,G=k; s,m=verts[k]
    cm=min(s,m)
    for c in ((x+1,u,b,2*G), valid_I(x,u,b,G)):
        if c is None or c in verts: continue
        cs=slope(*c[:3])
        if cs>C1: continue
        verts[c]=(cs,cm); stack.append(c)
print('orbit pts',L,'vertices',len(verts), file=sys.stderr)
from collections import Counter
print(sorted(Counter(k[2] for k in verts).items()), file=sys.stderr)
pickle.dump(verts,open(f'verts{sys.argv[1]}.pkl','wb'))
