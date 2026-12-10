import sys, random
sys.path.insert(0,sys.argv[1])
from cells import search
# usage: samp.py <dir> mode cap nsamp j3 n1 n2 ...
mode=sys.argv[2]; cap=int(sys.argv[3]); ns=int(sys.argv[4]); j3=int(sys.argv[5])
for n in map(int,sys.argv[6:]):
    random.seed(7+n); M=144*(1<<n)*3**j3; op=0; hs={}; L=[]
    for _ in range(ns):
        k=random.randrange((1<<n)*3**j3); u0=59+144*k; w=search(u0,M,mode,cap)
        if w is None:
            op+=1; v=(27*u0-1)//8; h=((v+1)&-(v+1)).bit_length()-1; hs[h]=hs.get(h,0)+1
        else: L.append(len(w))
    print(f"n={n} j3={j3} mode={mode} cap={cap} sample={ns} open={op} frac={op/ns:.4f} log2count={n+__import__('math').log2(max(op,1)/ns):.2f} h={dict(sorted(hs.items()))} maxlen={max(L) if L else 0}",flush=True)
