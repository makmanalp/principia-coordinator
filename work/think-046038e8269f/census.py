# Coverage census: random residue classes of a bottom row, B = 2^a*3^c0*z + r0, share closed by a meet word.
import sys, os, random, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from meet import *
row=sys.argv[1]; a=int(sys.argv[2]); N=int(sys.argv[3]); maxn=int(sys.argv[4]); out=open(sys.argv[5],'a')
base={'224':(244,288),'303':(91,144),'314':(82,288)}[row]
random.seed(int(sys.argv[6]) if len(sys.argv)>6 else 1)
ok=tot=skip=0; t0=time.time()
for t in range(N):
    # random B in the row, take its class mod 2^a*27
    Bs=base[0]+base[1]*random.getrandbits(a+10)
    D=-Bs   # Game takes r = (-D) mod 2^a adjusted to res mod 3^c0
    try: g=Game(D,a,Bs%27,False,None,3)
    except AssertionError: skip+=1; continue
    assert g.r0%(1<<a)==Bs%(1<<a) and g.r0%27==Bs%27
    r=g.search(4.0,maxn); tot+=1
    if r[0]=='meet':
        ok+=1; print("OK",a,g.r0,g.tar,"|",rl(r[1]),"|",rl(r[2]),file=out,flush=True)
    else: print("NO",a,g.r0,g.tar,file=out,flush=True)
    if t%10==9: print(f"# row {row} a={a}: {ok}/{tot} closed, {skip} skipped (price not uniform), {round(time.time()-t0)}s",file=out,flush=True)
print(f"# FINAL row {row} a={a}: {ok}/{tot} closed, {skip} skipped, maxnodes {maxn}",file=out,flush=True)
