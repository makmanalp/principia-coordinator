def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v_of(q):
    H=3**(q-2); m=3**q
    return (-2*pow(pow(2,H+4,m),-1,m))%m
# 1. lifting lemma, q=6
q=6;H=3**(q-2);v=v_of(q);D=H+4
cnt=0
for i in (5,9,12,20):
    s=2**(D-i)*v*3**(i-3)-1
    layer=[(s,0)]
    for l in range(1,15):
        nxt=[]
        for (x,b) in layer:
            nxt.append((2*x,b))
            if x%3==2 and b+1<=i-3: nxt.append(((2*x-1)//3,b+1))
        layer=nxt
        for (y,b) in layer:
            M=2**(l+D-i)*3**(i-3-b)*v-y
            z=-M
            for _ in range(l): z=T(z)
            assert M>=1 and z==-1,(i,l,y)
            cnt+=1
print("lifting lemma: checked",cnt,"ancestors at q=6")
# 2. 3-adic limit of G_q=(B_q+8)/3^q
N=40;mod=3**N
lam=0
for n in range(1,3*N):
    nn=n;e=0
    while nn%3==0: nn//=3;e+=1
    lam-= 3**(n-e)*pow(nn,-1,mod)
lam%=mod
for q in range(6,13):
    H=3**(q-2);v=v_of(q);kap=13 if q%2==0 else 7
    G=(16*2**H*v+2)//3**q
    t=(lam+3*kap)%mod
    assert t%9==0
    lim=(-2*(t//9))%3**(N-2)
    d=(G-lim)%3**(N-2);e=0
    while d%3==0 and e<N: d//=3;e+=1
    print("q",q,"G_q = -(2/9)(log(-2)+3kappa) mod 3^",e)
