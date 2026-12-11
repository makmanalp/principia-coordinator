"""Independent integer replay (semcheck.py of work/think-48c702d2e2e0, same move semantics) for the trees built here.
usage: sem2.py file e"""
import sys,re
src=open('<repo>/work/think-48c702d2e2e0/semcheck.py').read()
src=src[:src.index("for f,M,r in")]
exec(src)
f=sys.argv[1]; e=int(sys.argv[2]); M=4**(e+1); r=2*4**e+1
sys.setrecursionlimit(100000)
tr=parse(open(f).read()); st=[0]; check(tr,1,3,M,r,st)
import hashlib
print(f,'M',M,'r',r,'leaves',st[0],'integer replay OK (42 values of t per leaf)','sha256',hashlib.sha256(open(f,'rb').read()).hexdigest()[:16],'bytes',len(open(f).read()))
