import json
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(k,n):
    for _ in range(k): n=T(n)
    return n
def slope(k,n):
    s=1
    for _ in range(k):
        s*= 1 if n%2==0 else 3; n=T(n)
    return s
def valid(c):
    k0,A1,a1,q1,A2,s2,q2=c
    B0=10+144*k0; U0=9*B0-1
    return (A1%4==3 and (2**a1*q1)%4==0 and A2%4==3 and (2**s2*q2)%4==0 and
      it(a1,A1)==it(4,B0) and slope(a1,A1)*q1==slope(4,B0)*177147 and
      it(a1+4,16*A1+15)==it(s2,A2) and slope(a1+4,16*A1+15)*q1==slope(s2,A2)*q2 and
      it(s2+4,16*A2+15)==it(4,U0) and slope(s2+4,16*A2+15)*q2==slope(4,U0)*1594323)
two=json.load(open('two.json'))
assert all(valid(c) for c in two), 'invalid'
import random
for c in two[:200]:
    k0,A1,a1,q1,A2,s2,q2=c
    for t in [0,1,7,random.randrange(10**30)]:
        B=10+144*(k0+19683*t); x1=A1+2**a1*q1*t; x2=A2+2**s2*q2*t
        assert it(a1,x1)==it(4,B) and it(a1+4,16*x1+15)==it(s2,x2) and it(s2+4,16*x2+15)==it(4,9*B-1)
d=json.load(open('nine.json'))
def sdiff(l,s):
    out=[]
    for a in l:
        i=0
        while i<len(s) and s[i]<a: i+=1
        s=s[i:]
        if s and s[0]==a: pass
        else: out.append(a)
    return out
U=list(range(9)); m=9
while m<19683:
    M=3*m; new=[k for (mm,k) in d['certs'] if mm==M]
    U=sdiff(U+[u+m for u in U]+[u+2*m for u in U],new); print(M,len(U)); m=M
assert U==[c[0] for c in two]
print('ok')
