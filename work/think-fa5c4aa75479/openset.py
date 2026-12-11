# openset.py H file... : closed leaves from files; print the open complement (maximal cylinders down to the deepest closed depth) and shell stats
import sys
from fractions import Fraction
H=int(sys.argv[1]); nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0); r0=20+(1<<(H+2))*nu; a0=H+3
closed=set()
for f in sys.argv[2:]:
    for l in open(f):
        if l.startswith('CLOSED'):
            h=l.split(); closed.add((int(h[1]),int(h[2])))
pref=set()
for (a,r) in closed:
    for b in range(a0,a): pref.add((b,r%((1<<b)*9)))
opens=[]
def walk(a,r):
    if (a,r) in closed: return
    if (a,r) not in pref: opens.append((a,r)); return
    walk(a+1,r); walk(a+1,r+(1<<a)*9)
walk(a0,r0)
cm=sum(Fraction(1,1<<(a-a0)) for a,_ in closed); om=sum(Fraction(1,1<<(a-a0)) for a,_ in opens)
assert cm+om==1
print(f"closed {len(closed)} measure {cm} = {float(cm):.6f}; open {len(opens)} measure {float(om):.6f}")
import collections
d=collections.Counter(a-a0 for a,_ in opens); print("open by depth of t:",sorted(d.items()))
# shell: x = 81 n + 7, B = 20 + 2^(H+2) n ; V = v2(x) uniform on cylinder?
def v2(x): return (x&-x).bit_length()-1
sh=collections.Counter()
for a,r in opens:
    n=(r-20)>>(H+2); x=81*n+7; per=81*((1<<a)*9>>(H+2))
    V=v2(x); sh[V if V<v2(per) else 'contains -7/81 to depth %d'%v2(per)]+=Fraction(1,1<<(a-a0))
print("open measure by shell V=v2(81n+7):",[(k,float(v)) for k,v in sorted(sh.items(),key=str)])
if '-w' in sys.argv: pass
with open(f'open{H}.txt','w') as o:
    for a,r in sorted(opens): o.write(f"OPEN {a} {r}\n")
