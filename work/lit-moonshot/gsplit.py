# Forward rule F(u): R(4u-1) => R(64u-1) factors as four one-step links G(v): R(4v-1) => R(8v-1), v=u,2u,4u,8u.
# Phase p(v) = (tau(8v-1)-tau(4v-1)-1) mod 2; the arms of G(v) meet at offset 1 iff p=0. u in E iff 3∤u and sum p odd.
from functools import lru_cache
import sys
sys.setrecursionlimit(100000)
cache={1:0}
def tau(n):
    st=[]
    while n not in cache:
        st.append(n); n = n//2 if n%2==0 else (3*n+1)//2
    t=cache[n]
    for m in reversed(st):
        t+=1; cache[m]=t
    return t
N=60000
def p(v): return (tau(8*v-1)-tau(4*v-1)-1)%2
from collections import Counter
pat=Counter(); E=0; tot=0
byres=Counter(); allres=Counter()
for u in range(1,N+1):
    if u%3==0: continue
    tot+=1
    ps=tuple(p(u<<j) for j in range(4))
    if sum(ps)%2==1:
        E+=1; pat[ps]+=1
print("3∤u:",tot,"in E:",E)
for k,v in sorted(pat.items(), key=lambda z:-z[1]): print(k,v)
# one-step set E_G by residue of v
cnt=Counter(); odd=Counter()
for v in range(1,8*N+1):
    r=v%4 if v%2 else ('even')
    cnt[r]+=1; odd[r]+=p(v)
print("share of v<=%d with p odd (G unbalanced), by v mod 4:"%(8*N))
for r in cnt: print(r,cnt[r],odd[r],round(odd[r]/cnt[r],4))
# by 2-adic valuation of v and 3-divisibility
c2=Counter(); o2=Counter()
for v in range(1,8*N+1):
    a=(v&-v).bit_length()-1; key=(min(a,6), v%3==0)
    c2[key]+=1; o2[key]+=p(v)
for key in sorted(c2): print("v2,3|v",key,c2[key],round(o2[key]/c2[key],4))
