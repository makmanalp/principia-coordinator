import json,sys,collections
rays=[tuple(r) for r in json.load(open(sys.argv[1]))]
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
# check RayBounds
print('bound ok', all(r[2]<196609*r[0] and r[3]<=196609*r[1] for r in rays))
memo={}
def inS(c):
    if c%144!=10: return False
    if c in memo: return memo[c]
    res=False
    for sb,ss,pb,ps in rays:
        if c>=pb and (c-pb)%ps==0:
            s=sb+ss*((c-pb)//ps)
            if not drops(s): res=True;break
    memo[c]=res; return res
def hits(n):
    """elements of X on forward orbit of n before reaching 1"""
    h=[];x=n
    while x!=1:
        if x%144==10 and inS(x): h.append(('S',x))
        if x%1296==89 and inS((x+1)//9): h.append(('9S-1',x))
        x=T(x)
    return h
N=int(sys.argv[2])
miss=0; cnt=0; firstmiss=[]
cand=0
for n in range(2,N):
    cnt+=1
    h=hits(n)
    if not h:
        miss+=1
        if len(firstmiss)<8: firstmiss.append(n)
print('n<%d: orbits (to 1) missing X entirely: %d of %d'%(N,miss,cnt), firstmiss)
print('S members below 10^5:',sum(inS(c) for c in range(10,100000,144)), [c for c in range(10,20000,144) if inS(c)][:12])
# long survivors: path records / big total stopping
import itertools
for n in [27,703,6171,77031,837799,8400511,63728127,670617279, 9780657631, 2**40-1, 2**60-1, 27*2**30+1]:
    h=hits(n); 
    x=n;L=0
    while x!=1: x=T(x);L+=1
    print(n,'orbit len',L,'X-hits',len(h),h[:3])
