"""G=3: refine with cap 60000 to level 14, then attack the survivors with a large cap."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import descend
G=int(sys.argv[1]); L1=int(sys.argv[2]); big=int(sys.argv[3]); L2=int(sys.argv[4])
rules=[]; todo=[(1,0)]
for lv in range(L2):
    p=3 if lv%3==2 else 2; nxt=[]
    cap=60000 if lv<L1 else big; K=10 if lv<L1 else 16
    for A,B in todo:
        for i in range(p):
            A2,B2=A*p,B+i*A
            r=descend(A2,B2,G,True,cap,K)
            if r is None: nxt.append((A2,B2))
            else: rules.append((A2,B2,r[0]))
    todo=nxt
    print("level",lv+1,"stuck",len(todo),"rules",len(rules),flush=True)
    if not todo: break
open(f"cert_G{G}.txt","w").write(''.join(f"{A} {B} {w}\n" for A,B,w in rules))
print("STUCK",todo)
