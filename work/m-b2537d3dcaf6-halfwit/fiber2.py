import sys
sys.path.insert(0,sys.argv[1])
from fork import moves
from collections import deque, Counter
def closes(u0,M,smax,limit):
    seen={(u0,M)}; dq=deque([(u0,M,"")])
    while dq:
        x0,s,w=dq.popleft()
        if x0>0 and 19*x0<u0 and 19*s<=M: return w,True,len(seen)
        for y0,t,l in moves(x0,s,u0,M):
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); dq.append((y0,t,w+l))
            if len(seen)>limit: return None,False,len(seen)
    return None,True,len(seen)
n=int(sys.argv[2]); smax=int(sys.argv[3]); mmax=int(sys.argv[4]); limit=int(sys.argv[5])
Mk=1<<n; kstar=(-34*pow(81,-1,Mk))%Mk
openc=[0]
for m in range(0,mmax+1):
    T=3**m; nxt=[]; closed=0; inex=0; mx=0; words=Counter()
    for r in openc:
        k=(kstar*T*pow(T,-1,Mk) + r*Mk*pow(Mk,-1,T))%(Mk*T) if m else kstar
        u0=59+144*k; M=144*Mk*T
        w,exh,sz=closes(u0,M,smax,limit); mx=max(mx,sz)
        if w is None: nxt.append(r); inex+=(not exh)
        else: closed+=1; words[w]+=1
    c3=Counter(r%9 for r in nxt)
    print(f"m={m} tested={len(openc)} closed={closed} open={len(nxt)} notexh={inex} maxreach={mx} meas={len(nxt)/T:.4f} open by k mod 9={dict(sorted(c3.items()))} top words={words.most_common(3)}",flush=True)
    openc=[r+j*T for r in nxt for j in range(3)]
