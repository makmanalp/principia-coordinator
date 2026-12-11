import sys,random,json,collections,io,contextlib
sys.argv=['x','16']
with contextlib.redirect_stdout(io.StringIO()):
    exec(open('phase.py').read().split("if __name__")[0])
from math import gcd
random.seed(int(sys.argv[1]) if False else 13)
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
gates=[(s,c) for s,cs in FOOT.items() for c in cs if v(s,3)<=10 and (c-2098)%gcd(s,2304)==0]
print('foot gates usable',len(gates),flush=True)
import os
bits=int(os.environ.get('BITS','66')); N=int(os.environ.get('N','200000'))
hist=collections.Counter(); found=[]; tested=0
for it in range(N):
    s,c=random.choice(gates)
    # B = c mod s, = 2098 mod 2304
    g=gcd(s,2304); M=s//g*2304
    b=c
    while b%2304!=2098: b+=s
    B=b%M+M*random.randrange(2**bits//M, 2**(bits+1)//M)
    h=(B-82)//288
    if not F2(h) or not MiddleS(B) or FloorS(B): continue
    tested+=1
    d=D(B); hist[abs(d)//10*10]+=1
    if d not in S2 and d in S3: found.append((B,d,s,c)); print('FOUND',B,d,s,c,flush=True)
print('tested',tested,sorted(hist.items()))
json.dump(found,open('found_%d.json'%bits,'w'))
