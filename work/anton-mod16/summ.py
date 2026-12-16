#!/usr/bin/env python3
"""Summarise fast.c outputs (one or more part files, summed). usage: summ.py file1 [file2 ...]  -> table + residue breakdown"""
import sys, math
SC={9:2,14:2,2:-1,5:-1,10:-1,13:-1}
def load(files):
    D={}
    for f in files:
        lines=open(f).read().split('\n'); i=0
        while i<len(lines):
            if lines[i].startswith('N '):
                p=lines[i].split(); n=int(p[1]); Y=int(p[2])
                hs=[float(p[5]),float(p[9])]; es=[float(p[13]),float(p[17])]
                w=lines[i+1].split()[1:]
                d=D.setdefault(n,{'Y':Y,'H':[0,0],'E':[0,0],'W':[[0]*16,[0]*16],'C':[[0]*16,[0]*16]})
                for s in range(2):
                    d['H'][s]+=hs[s]; d['E'][s]+=es[s]
                    for r in range(16):
                        k=(s*16+r)*2; d['W'][s][r]+=float(w[k]); d['C'][s][r]+=int(w[k+1])
                i+=2
            else: i+=1
    return D
def S(d,c,side=None):
    sides=[0,1] if side is None else [side]
    return c*sum(SC.get(r,0)*d['W'][s][r] for s in sides for r in range(16))
if __name__=="__main__":
    D=load(sys.argv[1:])
    print("n Y_n S_n S_low(x<=Xn) S_high | H_n W(9,14) Wneg | E_n Sadapt=2H-E  [sqrt(pi n)-scaled]")
    for n in sorted(D):
        d=D[n]; c=math.sqrt(math.pi*n)
        pos=c*sum(d['W'][s][r] for s in (0,1) for r in (9,14)); neg=c*sum(d['W'][s][r] for s in (0,1) for r in (2,5,10,13))
        print(n,d['Y'],"%.6f %.6f %.6f | %.6f %.6f %.6f | %.6f %.6f"%(S(d,c),S(d,c,0),S(d,c,1),c*sum(d['H']),pos,neg,c*sum(d['E']),c*(2*sum(d['H'])-sum(d['E']))))
    import os
    if os.environ.get('RESID'):
        for n in [int(a) for a in os.environ['RESID'].split(',')]:
            d=D[n]; c=math.sqrt(math.pi*n)
            print("n=%d residue weights sqrt(pi n)*sum 1/x over final residue (all x<=Y_n):"%n)
            print(" ".join("%d:%.5f"%(r,c*(d['W'][0][r]+d['W'][1][r])) for r in range(16)))
