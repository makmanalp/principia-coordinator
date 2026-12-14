#!/usr/bin/env python3
# analyze.py FILE d [k] -- compare exact first-entry shares (entry.c output) with the Syracuse-density model.
import sys, math
sys.path.insert(0,'.')
from phi import phi
f=sys.argv[1]; d=int(sys.argv[2]); k=int(sys.argv[3]) if len(sys.argv)>3 else 9
verbose=len(sys.argv)>4
C={}; E={}; T={}; close=None
for line in open(f):
    w=line.split()
    if w[0]=='#': close=(int(w[5])+1,int(w[8]))
    elif w[0]=='C': C[int(w[1])]=(int(w[2]),int(w[3]))
    elif w[0]=='E': E[(int(w[1]),int(w[2]))]=tuple(map(int,w[3:6]))
    elif w[0]=='T': T[int(w[1])]=tuple(map(int,w[2:5]))
    elif w[0]=='Z': odd=tuple(map(int,w[-3:])); none=tuple(map(int,w[2:5]))
chain=set(x for x,a in C.values())
LN=math.log(4/3)
def pred_branch(x,e,kk=k):
    t=(1<<e)*x-d
    if t<=0 or t%3: return None
    p=t//3
    if p%3==0: return (p,0.0)
    return (p, 2*phi(kk,p,d)/(p*LN))
tot_obs=[0,0,0]; tot_pred=0; tot_pred7=0
print("# i x a_in | observed share at 3 cutoffs | model k=%d, k=%d | obs*x (=G_i) | sum 1/x so far"%(k,k-2))
s1=0
for i in sorted(C):
    x,a=C[i]
    pr=0; pr7=0
    for e in range(1,70):
        b=pred_branch(x,e)
        if b is None or b[0] in chain: continue
        pr+=b[1]; pr7+=pred_branch(x,e,k-2)[1]
    obs=[T[i][c]/odd[c] for c in range(3)]
    for c in range(3): tot_obs[c]+=obs[c]
    tot_pred+=pr; tot_pred7+=pr7; s1+=1/x
    print("%3d %8d %2d | %.6f %.6f %.6f | %.6f %.6f | %7.3f | %.5f"%(i,x,a,obs[0],obs[1],obs[2],pr,pr7,obs[2]*x,s1))
    if verbose:
        for e in range(1,40):
            b=pred_branch(x,e)
            if b is None: continue
            o=E.get((i,e),(0,0,0))[2]/odd[2]
            print("        e=%2d p=%d %s obs %.6f model %.6f"%(e,b[0],"ON-CHAIN" if b[0] in chain else ("dead(3|p)" if b[0]%3==0 else ""),o,b[1]))
print("TOTAL observed %.6f %.6f %.6f   model %.6f (k=%d) %.6f (k=%d)   1-none/odd %.6f"%(tot_obs[0],tot_obs[1],tot_obs[2],tot_pred,k,tot_pred7,k-2,1-none[2]/odd[2]))
