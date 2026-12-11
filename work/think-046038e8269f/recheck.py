# Re-verify every OK line of the census files with verify.affine + verify.concrete (exact W on integers).
import sys, os, random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import verify
from verify import *
verify.C0=3; n=0
for f in sys.argv[1:]:
    for l in open(f):
        if not l.startswith('OK'): continue
        head,wB,w9=l.split('|'); t=head.split()
        a,r0=(int(t[1]),int(t[2])) if len(t)==4 else (int(t[2]),int(t[3]))
        wB=parse(wB.strip()) if wB.strip() else ''; w9=parse(w9.strip()) if w9.strip() else ''
        res=r0%27
        rr,tar,x,y,s=affine(-r0,a,wB,w9,'meet',res); assert rr==r0
        for z in (0,1,2,3,5,8,13,10**30+1,2**200+17): concrete(-r0,a,wB,w9,z,'meet',res)
        n+=1
print("rechecked",n,"words: all OK")
