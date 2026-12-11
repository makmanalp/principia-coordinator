# complete.py H tree.out : print CLOSED lines and the complement of the closed leaves as maximal OPEN dyadic cylinders.
import sys
H=int(sys.argv[1]); nu=next(v for v in range(1,18,2) if ((1<<H)*v-56)%72==0); r0=20+(1<<(H+2))*nu; a0=H+3
closed=set(); lines=[]
for l in open(sys.argv[2]):
    if l.startswith('CLOSED'):
        h=l.split(); closed.add((int(h[1]),int(h[2]))); lines.append(l.rstrip('\n'))
amax=max(a for a,_ in closed)
pref=set()
for (a,r) in closed:
    for b in range(a0,a): pref.add((b,r%((1<<b)*9)))
def walk(a,r):
    if (a,r) in closed: return
    if (a,r) not in pref: print("OPEN",a,r); return
    walk(a+1,r); walk(a+1,r+(1<<a)*9)
for l in lines: print(l)
walk(a0,r0)
