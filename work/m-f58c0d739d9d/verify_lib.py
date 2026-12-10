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
