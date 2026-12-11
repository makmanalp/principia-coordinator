import json,sys
rays=[tuple(r) for r in json.load(open(sys.argv[1]))]
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def drops(n):
    x=n
    for _ in range(n.bit_length()+1):
        if 0<x<n: return True
        x=T(x)
    return False
def inS(c):
    if c%144!=10: return False
    for sb,ss,pb,ps in rays:
        if c>=pb and (c-pb)%ps==0 and not drops(sb+ss*((c-pb)//ps)): return True
    return False
# path 2: odd elements all = 1 mod 4 (avoids Terras survivors X0)
y=5; path=[y]; kmin=2; ks=[]
for rnd in range(40):
    assert y%4==1 and y%3!=0
    k=kmin
    while (pow(2,k,9)*y)%9 not in (2,8): k+=1
    ks.append(k); kmin=k+1
    for j in range(1,k+1): path.append(y*2**j)
    w=(2**(k+1)*y-1)//3; assert (2**(k+1)*y-1)%3==0
    path.append(w); y=w
assert all(T(path[i+1])==path[i] for i in range(len(path)-1))
assert all(drops(p) for p in path if p>1)
print('path2 ok',ks[:8])
# trivial orbit relation among S members
N=2000000; tot=0; a=0; b=0; exa=[];exb=[]
for B in range(10,N,144):
    if not inS(B): continue
    tot+=1; u=9*B-1
    x=B; hit=False
    while x!=1:
        x=T(x)
        if x==u: hit=True;break
    if hit: a+=1; exa.append(B)
    x=u; hit=False
    while x!=1:
        x=T(x)
        if x==B: hit=True;break
    if hit: b+=1; exb.append(B)
print('S members <',N,':',tot,'9B-1 on orbit of B:',a,exa[:5],'B on orbit of 9B-1:',b,exb[:5])
