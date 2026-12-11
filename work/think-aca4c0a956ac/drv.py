# Dumdum7 driver: companion-five callers h=7+8t, start from cells (seed,period) given, dyadic splits to mmax.
# usage: drv.py "d list" E mmax maxn slack cap out seed:period ...
import sys,time,random,os
sys.path.insert(0,'<repo>/work/price-game-dunce4')
import pg
from fractions import Fraction
dv=[None if x=='-' else int(x) for x in sys.argv[1].split(',')]; d=dict(zip(pg.CL,dv)); E=int(sys.argv[2])
mmax,maxn=int(sys.argv[3]),int(sys.argv[4]); slack=float(sys.argv[5]); cap=float(sys.argv[6]); out=open(sys.argv[7],'a')
random.seed(7)
stack=[tuple(map(int,a.split(':'))) for a in sys.argv[8:]]
t0=time.time(); cm=Fraction(0); op=Fraction(0); nc=nt=0
while stack:
    nxt=[]
    for seed,period in stack:
        share=Fraction(8,period)
        if time.time()-t0>cap:
            print("OPEN",seed,period,"(cap)",file=out,flush=True); op+=share; continue
        nt+=1
        try: w=pg.attempt('o25',seed,period,d,E,maxn,slack)
        except AssertionError as ex:
            print("REPLAYFAIL",seed,period,repr(ex)[:200],file=out,flush=True); w=None
        t,m=pg.fac(period)
        if w is not None:
            nc+=1; cm+=share
            print("CLOSED",seed,period,"|",w[0],"|",w[1],"| seeds",w[3],"| gates",w[2],file=out,flush=True)
        elif m<mmax: nxt.extend((seed+i*period,2*period) for i in range(2))
        else: print("OPEN",seed,period,file=out,flush=True); op+=share
    print(f"# level done: tried {nt} closed {nc} share {float(cm):.5f} ({cm}) open-final {float(op):.5f} pending {len(nxt)} t={time.time()-t0:.0f}s",file=out,flush=True)
    stack=nxt
print("END",file=out,flush=True)
