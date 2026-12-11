#!/usr/bin/env python3
"""Row 224 height H: m-ary refinement of open dyadic cylinders (a,r): B = r + 2^a*9*(j + m z'), j<m.
Gates: uniformly Cheap7 in row 224 (not the caller height H, unless half size) or row 314; no row 303.
usage: tern6.py H infile R budget m outfile [cap_seconds]
Engine: Dumdum4's term-graph BFS (think-2c1226c5640a/tern.py) on Dumdum2's split.py."""
import sys, os, time, json
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
from split import term, classify, verify
from collections import deque
def edges(F,Ba,Bb,R,H):
    maxb=Bb<<R; st=[F]
    while st:
        a,b=st.pop()
        if b%2==0:
            for side,(al,be) in (('L',(a,b)),('U',((a+1)//9,b//9) if (a%9==8 and b%9==0) else (0,0))):
                cl=classify(al,be) if al>0 else None
                if cl is None or cl[0]=='303': continue
                if al%9!=1 or be%9!=0: continue
                if cl[:2]==('224',H):
                    if not (2*al<=Ba and 2*be<=Bb): continue
                elif al>(Ba<<R) or be>maxb: continue
                yield (term(9*al-1,9*be) if side=='L' else term(al,be)),(al,be),side,cl
        if 2*b<=maxb*9:
            st.append((2*a,2*b))
            if b%3==0 and a%3==2: st.append(((2*a-1)//3,2*b//3))
def solve(Ba,Bb,R,budget,H):
    X=term(Ba,Bb); Y=term(9*Ba-1,9*Bb)
    if X==Y: return [],0
    par={X:None,Y:None}; side={X:0,Y:1}
    dq=[deque([X]),deque([Y])]; n=0
    while dq[0] or dq[1]:
        for s in (0,1):
            if not dq[s]: continue
            F=dq[s].popleft(); n+=1
            if n>budget: return None,n
            for (G,c,sd,cl) in edges(F,Ba,Bb,R,H):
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
    H=int(sys.argv[1]); inf=sys.argv[2]; R=int(sys.argv[3]); budget=int(sys.argv[4]); m=int(sys.argv[5]); out=open(sys.argv[6],'a')
    cap=float(sys.argv[7]) if len(sys.argv)>7 else 1e9; t0=time.time()
    cells=[(int(l.split()[1]),int(l.split()[2])) for l in open(inf) if l.startswith('OPEN')]
    nc=0
    for (a,r) in cells:
        for j in range(m):
            if time.time()-t0>cap: print("SKIP",a,r,j,m,file=out,flush=True); continue
            Ba=r+(1<<a)*9*j; Bb=(1<<a)*9*m
            p,n=solve(Ba,Bb,R,budget,H)
            if p is None: print(f"TOPEN {a} {r} {j} {m} nodes {n} t={time.time()-t0:.0f}",file=out,flush=True)
            else:
                verify(p); nc+=1
                print(f"TCLOSED {a} {r} {j} {m} | {Ba} {Bb} | "+json.dumps([[c[0],c[1],sd,list(cl)] for (_,c,sd,cl,_) in p])+f" | nodes {n} t={time.time()-t0:.0f}",file=out,flush=True)
    print("END closed",nc,"of",m*len(cells),f"t={time.time()-t0:.0f}",file=out,flush=True)
