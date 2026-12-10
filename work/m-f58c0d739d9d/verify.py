# Independent replay of hits.jsonl from u and v, with the Form semantics of kolpakov's replay.py
# (n-b8ef501f28), plus a concrete-integer replay on several cofactors. Stdlib only.
import sys,json
from math import gcd
m9=((36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280))
joint=m9+((288,244),(288,28))
def free(b,s): return all((b-r)%gcd(s,m)!=0 for m,r in joint)
def walk(b,s,word):
    cs=[]
    for mv in word:
        assert b>0 and s>=0
        if mv=='H': assert b%2==0 and s%2==0; b//=2; s//=2
        elif mv=='D': b*=2; s*=2
        elif mv=='O': assert b%2==1 and s%2==0; b=(3*b+1)//2; s=3*s//2
        elif mv=='I': assert b%3==2 and s%3==0; b=(2*b-1)//3; s=2*s//3
        elif mv=='G': cs.append((b,s)); b=9*b-1; s*=9
        elif mv=='R': assert (b+1)%9==0 and s%9==0; b=(b+1)//9; s//=9; cs.append((b,s))
        else: raise ValueError(mv)
    return (b,s),cs
def num(n,word):
    cs=[]
    for mv in word:
        if mv=='H': assert n%2==0; n//=2
        elif mv=='D': n*=2
        elif mv=='O': assert n%2==1; n=(3*n+1)//2
        elif mv=='I': assert n%3==2; n=(2*n-1)//3
        elif mv=='G': cs.append(n); n=9*n-1
        elif mv=='R': assert (n+1)%9==0; n=(n+1)//9; cs.append(n)
    return n,cs
ok=0; rows=[]
for line in open(sys.argv[1]):
    h=json.loads(line); b=h['b']; k0,ks=h['k']
    T=(1635+2048*k0,2048*ks); assert T[0]%3**b==0 and T[1]%3**(b+1)==0 and (T[0]//3**b)%3!=0   # v3(T)=b exactly on the class
    U=(115+144*k0,144*ks); V=(3493+4374*k0,4374*ks); B=(4*U[0],4*U[1])
    assert 243*U[0]==1+8*V[0] and 243*U[1]==8*V[1] and B[0]%9==1 and B[1]%9==0 and free(*B)
    lw='DDDIDID'+'I'*b+h['lower']; uw='DIDIIIDDIDII'+'I'*b+h['upper']
    e1,c1=walk(*U,lw); e2,c2=walk(*V,uw)
    assert e1==e2
    for c in c1+c2:
        assert c[0]%9==1 and c[1]%9==0 and free(*c) and c[0]<B[0] and c[1]<=B[1]
    for i in (0,1,2,7,1000003):
        k=k0+ks*i; u=115+144*k; v=3493+4374*k
        n1,g1=num(u,lw); n2,g2=num(v,uw); assert n1==n2
        for c in g1+g2:
            assert c%9==1 and 0<c<4*u and all(c%m!=r for m,r in joint)
    ok+=1; rows.append((b,k0,ks,len(h['lower']),len(h['upper']),len(c1)+len(c2),sorted(set(c[0]%576 for c in c1+c2))))
print('verified',ok)
for r in rows[:int(sys.argv[2]) if len(sys.argv)>2 else 0]: print(r)
