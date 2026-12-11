import random,sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orb(n,steps):
    o=[n]
    for _ in range(steps): n=T(n); o.append(n)
    return o
def meets(a,b,D):
    # exists i,j<=D with T^i a = T^j b (value>2)
    sa=set(x for x in orb(a,D) if x>2)
    return any(x in sa for x in orb(b,D) if x>2)
random.seed(11)
hs=-4; D=int(sys.argv[1]); NS=int(sys.argv[2]); JS=[1,2,3,6,12,24,48,99,131]
cnt={j:[0,0,0] for j in JS}
for _ in range(NS):
    k=random.randrange(200,260); u=random.getrandbits(D+200)|1
    B=82+288*(hs+(1<<k)*u)
    oB=set(x for x in orb(B,k+5+D) if x>2); oU=set(x for x in orb(9*B-1,k+5+D) if x>2)
    for j in JS:
        c=82+288*(hs+(1<<(k-j))*u)
        l=any(x in oB for x in orb(c,k-j+5+D))
        r=any(x in oU for x in orb(9*c-1,k-j+5+D))
        cnt[j][0]+=l; cnt[j][1]+=r; cnt[j][2]+=(l and r)
for j in JS: print('j',j,'lower/upper/both of',NS,cnt[j])
