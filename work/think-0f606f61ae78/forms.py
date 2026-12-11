# Affine backward forms from the low gap-three tower N=3^(h+5)w-1, t=2^h w, t=23 mod 27, B=(8192t-34)/3.
# Forms in t (h-free): entries 2*x_i, x_i=2^(5-i)3^i t-1, i=1..5 (valid for every h).  Each form: y=al+be*s on t=r+R*s.
# python3 -I forms.py <Rmax exponent e> <cap log2>
import sys
from fractions import Fraction as Fr
E=int(sys.argv[1]); CAP=Fr(2**int(sys.argv[2]))
def T(x): return x//2 if x%2==0 else (3*x+1)//2
out=[]
def rec(al,be,r,R,path,K):
    # path: string of backward moves, 'd' double, 'o' odd preimage; K=# odd preimages off tower
    out.append((al,be,r,R,path,K))
    if Fr(2*be,R)<=CAP*4 and len(path)<60 and path.count('d')<34: rec(2*al,2*be,r,R,path+'d',K)
    if be%3==0:
        if al%3==2: rec((2*al-1)//3,2*be//3,r,R,path+'o',K+1)
    elif R<27*3**E:
        c=[c for c in range(3) if (al+be*c)%3==2][0]
        rec((2*(al+be*c)-1)//3,2*be,r+R*c,3*R,path+'o',K+1)
import sys; sys.setrecursionlimit(10000)
ent=[]
for i in range(1,6):
    co=2**(6-i)*3**i   # 2*x_i = co*t-2
    rec(co*23-2,co*27,23,27,'E%d'%i,0)
print('forms',len(out))
# checks: replay each form at 3 values of s, several h
import random
random.seed(1)
def reachN(y,t):
    h=(t&-t).bit_length()-1; w=t>>h; N=3**(h+5)*w-1
    x=y
    for _ in range(400):
        if x==N: return True
        x=T(x)
    return False
for f in random.sample(out,min(3000,len(out))):
    al,be,r,R,path,K=f
    for s in (0,1,2,random.getrandbits(40)):
        assert reachN(al+be*s,r+R*s),f
print('replay ok')
# admission.  i odd steps off tower needed to exceed tower power: K>=i+1 means o>=h+6
def sols(al,be,mod,res):
    return [s for s in range(mod) if (al+be*s)%mod==res]
low=[];up=[];off=[]
for al,be,r,R,path,K in out:
    i=int(path[1]); rho=Fr(be,R)
    if K<i+1: continue
    if rho<Fr(8192,3):
        ss=sols(al,be,144,10)
        if ss: low.append((rho,path,K,al,be,r,R,ss))
    if rho<24576:
        ss=sols(al,be,1296,89)
        if ss: up.append((rho,path,K,al,be,r,R,ss))
    if rho<Fr(24576,1769481):
        off.append((rho,path,K,al,be,r,R,[s for s in range(9) if (al+be*s)%9 in (1,8)]))
print('o>=h+6 forms:',sum(1 for f in out if f[5]>=int(f[4][1])+1),'lower-admissible',len(low),'upper-admissible',len(up),'offS-size',len(off))
import pickle; pickle.dump((low,up,off),open('adm_%d.pkl'%E,'wb'))
for name,L in (('LOW',low),('UP',up),('OFF',off)):
    L.sort(key=lambda z:(z[6],len(z[1])))
    for rho,path,K,al,be,r,R,ss in L[:12]:
        print(name,'rho=%.2f'%float(rho),path,'K',K,'y=%d+%d s, t=%d+%d s'%(al,be,r,R),'s mod',(144 if name=='LOW' else 1296 if name=='UP' else 9),ss[:6],len(ss))
