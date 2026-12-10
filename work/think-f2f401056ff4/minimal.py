import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import search
from search import v2,v3,mod3
def explore(r,N,p0,q0,maxg):
    out={}
    stack=[(F(p0),F(q0),0,())]
    while stack:
        p,q,cl,gs=stack.pop()
        while True:
            key=(p,q)
            if key in out and len(out[key][1])<=len(gs): break
            out[key]=(cl,gs)
            k=v2(p)+N
            if k<1: break
            val=p*r+q; dd=val.denominator; kk=min(k,8)
            val=val.numerator*pow(dd,-1,2**kk)%(2**kk)
            prec3=9+v3(p)
            if len(gs)<maxg:
                g=q-p/4
                if k>=4 and prec3>=2 and val%16==10 and mod3(g,9)==1:
                    stack.append((9*p,9*q-1,cl,gs+(('G',cl,str(p),str(q)),)))
                if k>=4 and prec3>=4 and val%16==9 and mod3(g,81)==8:
                    stack.append((p/9,(q+1)/9,cl,gs+(('R',cl,str(p/9),str((q+1)/9)),)))
            if val%2==0: p,q=p/2,q/2
            else: p,q=3*p/2,(3*q+1)/2
            cl+=1
    return out
def best(r,N,maxg):
    A=explore(r,N,1,0,maxg); B=explore(r,N,9,2,maxg)
    c=[(len(A[k][1])+len(B[k][1]),A[k][0]+B[k][0],k,A[k],B[k]) for k in A if k in B]
    return min(c) if c else None
maxN=int(sys.argv[1]); maxg=2
closed=[]  # (r,N)
for N in range(1,maxN+1):
    for r in range(2**N):
        if any(r%2**n==rr for rr,n,_ in closed): continue
        b=best(r,N,maxg)
        if b: closed.append((r,N,b))
import collections
free=[c for c in closed if c[2][0]==0]; gated=[c for c in closed if c[2][0]>0]
print("minimal purchase-free classes:",len(free),"density",float(sum(F(1,2**n) for _,n,_ in free)))
for r,n,b in free[:14]: print(" s=%d mod 2^%d: clocks %d,%d common value (%s)s+(%s)"%(r,n,b[3][0],b[4][0],b[2][0],b[2][1]))
print("minimal gated classes:",len(gated),"density",float(sum(F(1,2**n) for _,n,_ in gated)))
for r,n,b in gated[:14]: print(" s=%d mod 2^%d: arm1 %s | arm2 %s | meet clocks %d,%d"%(r,n,b[3][1],b[4][1],b[3][0],b[4][0]))
