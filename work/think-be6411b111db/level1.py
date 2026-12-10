# Exact check of the "formal primary coordinate" (level-1 centre) analysis for
# inverse D/I words from W = (3^J t - 1)/2^H on the (3;0,3) H=4 upper arm.
from fractions import Fraction as Fr
import sys, math
CYC17=[-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]
CYC5=[-5,-7,-10]
def T(x): return x//2 if x%2==0 else (3*x+1)//2
assert all(T(CYC17[k])==CYC17[(k+1)%11] for k in range(11))
A=[sum(1 for x in CYC17[:r] if x%2) for r in range(11)]   # a_r
def v3(n):
    n=abs(n);k=0
    while n%3==0: n//=3;k+=1
    return k
rows=[]
for r in range(11):
    x=CYC17[r]; d=1 if x%2 else 0; C=x+1+d; c=v3(C)
    L=2**d - Fr(2**c*C,3**c)
    rows.append((r,x,d,C,c,L,A[r]))
print("c list",[t[4] for t in rows]); print("L list",[int(t[5]) for t in rows]); print("a_r",A)
assert [t[4] for t in rows]==[1,0,0,0,4,1,0,0,3,0,1]
assert [int(t[5]) for t in rows]==[12,25,37,55,17,28,61,91,41,68,23]
def res3(q):  # residue mod 3 of a rational with denominator prime to 3
    return (q.numerator*pow(q.denominator,-1,3))%3
def fate(z):
    # forward orbit of a negative integer under T; returns name of the cycle reached, and whether z itself is periodic
    y=z
    for k in range(100000):
        if y==-1: return ('-1', z==-1)
        if y in CYC5: return ('-5', z in CYC5)
        if y in CYC17: return ('-17', z in CYC17)
        y=T(y)
    return ('?',None)
def enum(r,H,J):
    _,x,d,C,c,L,a=rows[r]
    om=Fr(3**J*C-2**(J+d),2**(H+J+d))
    depth=H+J+d
    out=[]  # (word, i, xi_c, loss)
    stack=[(om,'',0,Fr(1))]
    while stack:
        xi,w,i,loss=stack.pop()
        if len(w)==depth:
            assert xi.denominator==1
            out.append((w,i,int(xi),loss)); continue
        stack.append((2*xi,w+'D',i,loss))
        if res3(xi)==2:
            stack.append(((2*xi-1)/3,w+'I',i+1,loss*(1+Fr(1,2)/abs(xi))))
    return om,out
def rle(w):
    s='';k=0
    while k<len(w):
        j=k
        while j<len(w) and w[j]==w[k]: j+=1
        s+=w[k]+(str(j-k) if j-k>1 else ''); k=j
    return s
Jmax=int(sys.argv[1]) if len(sys.argv)>1 else 26
worst=0; per=[]; nwords=0; unknown=0
for r in range(11):
    _,x,d,C,c,L,a=rows[r]
    for H in (1,2,3):
        Fb=math.exp(2**(H+d)/(abs(C)-0.17))*1.5**(H+d)
        for J in range(11,Jmax+1):
            om,out=enum(r,H,J)
            nwords+=len(out)
            for w,i,xc,loss in out:
                assert xc<=-2
                assert float(loss)<=Fb, (r,H,J,w,float(loss),Fb)
                worst=max(worst,float(loss)/Fb)
                f,p=fate(xc)
                if f=='?': unknown+=1
                if p: per.append((r,H,J,rle(w),i-J,xc,f))
print("words enumerated",nwords,"max loss/bound",round(worst,4),"unknown fates",unknown)
from collections import Counter
print("periodic clearing centres:",len(per))
cnt=Counter((p[0],p[1],p[3].replace('I'+str(p[2]),'I^J').replace('I'+str(p[2]-1),'I^(J-1)').replace('I'+str(p[2]+1),'I^(J+1)'),p[4],p[5],p[6]) for p in per)
for k,v in sorted(cnt.items()): print(k,v)
