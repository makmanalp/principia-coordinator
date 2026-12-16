import sys
sys.setrecursionlimit(10000)
def proj(x):
    seq=[x]; a=[]; y=x
    while y!=1:
        z=3*y+1; k=(z&-z).bit_length()-1; z>>=k; a.append(k); seq.append(z); y=z
    best=None; bi=0; s=0
    for i in range(len(a)):
        sc=4*s-7*i
        if best is None or sc>=best: best=sc; bi=i
        s+=a[i]
    return seq[bi], bi
v=5; MD=10; DC=40
bad=[]; n=0; Hd=[0.0]*(MD+1); Hf=[0.0]*(MD+1)
def dfs(x,i,d):
    global n
    n+=1; Hd[i]+=1/x
    p,b=proj(x)
    if p!=v or b!=i: bad.append((x,i,d,p,b))
    if i==MD: return
    r=x%3
    if r==0: return
    e=2 if r==1 else 1
    while d+e<=DC:
        if 4*(d+e)>=7*(i+1): dfs(((x<<e)-1)//3,i+1,d+e)
        e+=2
dfs(v,0,0)
print(n,len(bad),bad[:10])
