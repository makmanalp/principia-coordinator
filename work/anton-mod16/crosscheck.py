#!/usr/bin/env python3
"""Cross-check fast.c against ref.py (exact Fractions): S_n, H_n, E_walk vs C's E-class, for q=1,5,-1, n=6..15. usage: crosscheck.py ./fast"""
import subprocess, math, sys
sys.path.insert(0,'.')
import ref, summ
ok=True
for q in (1,5,-1):
    out=subprocess.run([sys.argv[1],str(q),'16'],capture_output=True,text=True).stdout
    open('/tmp/_cc.txt','w').write(out) if False else None
    import tempfile,os
    f=tempfile.NamedTemporaryFile('w',delete=False); f.write(out); f.close()
    D=summ.load([f.name]); os.unlink(f.name)
    for n in range(6,16):
        S,H,Ew,Ow,cls,_=ref.run(q,n); c=math.sqrt(math.pi*n); d=D[n]
        a=(c*float(S),c*float(H),c*float(Ew)); b=(summ.S(d,c),c*sum(d['H']),c*sum(d['E']))
        if max(abs(x-y) for x,y in zip(a,b))>1e-9: ok=False; print("MISMATCH",q,n,a,b)
print("crosscheck", "PASS" if ok else "FAIL")
