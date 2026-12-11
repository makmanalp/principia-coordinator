#!/usr/bin/env python3
"""Ternary refinement of the open row-303 h5 cells (Dumdum4). Exact integers.
usage: tern.py mode R budget   mode: 'ext' = gates in rows 224/314 only; 'free' = no gate (arms merge);
 'small' = any Cheap7 class but gate uniformly < B/2... (c <= B/2 in intercept and slope), excluding 303 h5/h6
Reuses Dumdum2's split.py (term, classify, verify)."""
import sys, os, time, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'think-acddea96310f', 'd2'))
from split import term, classify, verify
from collections import deque
CELLS=[(634,15),(8826,15),(15994,15),(4730,13),(9850,14),(5614,14)]
def edges(F,Ba,Bb,R,mode):
    maxb=Bb<<R
    st=[F]
    while st:
        a,b=st.pop()
        if b%2==0:
            for side,(al,be) in (('L',(a,b)),('U',((a+1)//9,b//9) if (a%9==8 and b%9==0) else (0,0))):
                cl=classify(al,be) if al>0 else None
                if cl is None: continue
                if al%9!=1 or be%9!=0: continue
                if mode=='ext':
                    if cl[0]=='303': continue
                    if al>(Ba<<R) or be>maxb: continue
                elif mode=='lt':
                    if cl[0]=='303' and cl[1]==6: continue
                    if not (al<Ba and be<=Bb): continue
                elif mode=='small':
                    if cl[0]=='303' and cl[1]>=5: continue
                    if not (2*al<=Ba and 2*be<=Bb): continue
                yield (term(9*al-1,9*be) if side=='L' else term(al,be)),(al,be),side,cl
        if 2*b<=maxb*9:
            st.append((2*a,2*b))
            if b%3==0 and a%3==2: st.append(((2*a-1)//3,2*b//3))
def solve(Ba,Bb,R,budget,mode):
    X=term(Ba,Bb); Y=term(9*Ba-1,9*Bb)
    if X==Y: return [],0
    if mode=='free': return None,0
    par={X:None,Y:None}; side={X:0,Y:1}
    dq=[deque([X]),deque([Y])]; n=0
    while dq[0] or dq[1]:
        for s in (0,1):
            if not dq[s]: continue
            F=dq[s].popleft(); n+=1
            if n>budget: return None,n
            for (G,c,sd,cl) in edges(F,Ba,Bb,R,mode):
                if G in side:
                    if side[G]!=s:
                        p=[(F,c,sd,cl,G)]
                        u=F
                        while par[u]: p.append(par[u]); u=par[u][-1]
                        u=G
                        while par[u]: p.append(par[u]); u=par[u][-1]
                        return p,n
                    continue
                side[G]=s; par[G]=(G,c,sd,cl,F); dq[s].append(G)
    return None,-n
if __name__=="__main__":
    mode=sys.argv[1]; R=int(sys.argv[2]); budget=int(sys.argv[3]); t0=time.time()
    out=[]
    for (r,d) in CELLS:
        for j in range(3):
            rr=r+j*2**d; m=3*2**d
            Ba=523+576*rr; Bb=576*m
            p,n=solve(Ba,Bb,R,budget,mode)
            if p is None: print(f"OPEN k={rr} mod {m} (cell {r} mod 2^{d}) nodes {n} t={time.time()-t0:.0f}",flush=True)
            else:
                verify(p)
                print(f"CLOSED k={rr} mod {m} (cell {r} mod 2^{d}) gates {len(p)} nodes {n} t={time.time()-t0:.0f}: "+" | ".join(f"{c[0]}+{c[1]}k' {cl}" for (_,c,_,cl,_) in p),flush=True)
                out.append({'r':rr,'m':m,'cell':[r,d],'gates':[[c[0],c[1],list(cl)] for (_,c,_,cl,_) in p]})
    json.dump(out,open(f'tern_{mode}_{R}.json','w'))
    print("END",len(out),"of",3*len(CELLS),flush=True)
