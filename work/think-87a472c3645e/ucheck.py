import json
from fractions import Fraction as Fr
rays=[tuple(r) for r in json.load(open('rays.json'))]
typ=json.load(open('types.json'))
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def meet(a,b,n=80):
    oa=[a];ob=[b]
    for _ in range(n): oa.append(T(oa[-1])); ob.append(T(ob[-1]))
    pos={}
    for j,v in enumerate(ob): pos.setdefault(v,j)
    for i,v in enumerate(oa):
        if v in pos: return (i,pos[v])
def v2(x):
    k=0
    while x%2==0: x//=2;k+=1
    return k
out=[]
for idx,(sb,ss,pb,ps) in enumerate(rays):
    if typ[str(idx)]!='U': continue
    a=Fr(ps,ss)
    if a>=2: continue
    i,j=meet(sb+ss*7,9*(pb+ps*7)-1)
    # uniform: parity word of source for i steps fixed iff 2^i | ss ; of upper arm for j steps iff 2^j | 9*ps
    uni = v2(ss)>=i and v2(9*ps)>=j
    b=Fr(pb)-a*sb
    # 4c-1 >= source ? i.e. is z>=m when source=m
    out.append((idx,sb%ss,ss,str(a),str(b),i,j,uni, 4*a>=1))
print(len(out), all(o[7] for o in out))
from collections import Counter
print(Counter((o[3]) for o in out))
print(Counter((o[5],o[6]) for o in out))
for o in out[:12]: print(o)
# distinct source classes
cl=sorted(set((o[2],o[1]) for o in out)); print(len(cl)); print(cl[:20])
# liveness census small
B=3*10**6
def drops(n):
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
live0=set(); liveo=set()
for idx,(sb,ss,pb,ps) in enumerate(rays):
    t=0
    while pb+ps*t<=B:
        s=sb+ss*t
        if not drops(s): (live0 if idx==0 else liveo).add(pb+ps*t)
        t+=1
S=live0|liveo
print("B<=",B,"|S|",len(S),"ray0-live",len(live0),"only other rays",len(liveo-live0),"only ray0",len(live0-liveo))
