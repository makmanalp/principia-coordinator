# exact-integer replay of D lines: concrete k, plain shortcut map, no affine arithmetic
import sys, random
random.seed(5)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def orb(x,n):
    o=[x]
    for _ in range(n): x=T(x); o.append(x)
    return o
def meets(a,b,n=80):
    return bool(set(orb(a,n))&set(orb(b,n)))
def ccls(c):
    assert c%288==82; h=(c-82)//288; r=h%32
    if r%2==0: return 'o1'
    if r%8==7: return 'o25'
    if r%16==3: return 'o26'
    if r%8==5: return 'o3'
    if r%16==1: return 'o4'
    if r==9: return 'o5'
    return 'paid'
def guard(h): return not ((46+162*h)%64==0 or (56+216*h)%128==0)
fn=sys.argv[1]; p=int(sys.argv[2]); q=int(sys.argv[3]); P=(1<<p)*3**q
n=0; worst=0
for ln in open(fn):
    if not ln.startswith('D '): continue
    _,t0,kind,i,ca,cb,cl=ln.split(); t0=int(t0); ca=int(ca); cb=int(cb)
    for k in [0,1,2,3,random.getrandbits(30),random.getrandbits(200),random.getrandbits(400)]:
        t=t0+P*k; B=2098+2304*t; c=ca+cb*k
        assert c>0 and c%9==1 and c<B, (t0,k)
        assert ccls(c)==cl and guard((c-82)//288), (t0,k)
        assert meets(B,c) and meets(9*B-1,9*c-1), (t0,k)
    n+=1; worst=max(worst,cb/(2304*P))
print('replayed',n,'cells ok; max slope ratio c/B',worst)
