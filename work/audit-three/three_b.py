# Independent replay of n-42ab403b01: guarded odd-depth 303 family, all cofactors.
import random
random.seed(7)
def T(x): return (3*x+1)//2 if x&1 else x//2
def word(x,k):
    w=''
    for _ in range(k): w+='O' if x&1 else 'H'; x=T(x)
    return w,x
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def guards(e,n): return (3**(e+2)*n)%32==13 and (2**(2*e+1)*n)%27==2
tot=0; early=0
def check(e,n):
    global tot,early
    x=3**e*n; assert (2**(2*e+1)*n+1)%3==0
    Cc=(2**(2*e+1)*n+1)//3
    assert x%32==5 and n%2==1 and n%3!=0
    assert Cc%144==91 and Cc%9==1 and Cc%16==11 and v2(3*Cc-1)==2*e+1
    w1,y1=word(Cc,2*e+6); w2,y2=word(9*Cc-1,2*e+6)
    assert w1=='O'+'OH'*e+'HOOHH' and w2=='H'+'OH'*e+'HHHHO', (e,n)
    assert y1==y2 and 32*y1==3**(e+2)*n+19
    # no earlier same-clock meeting
    a,b=Cc,9*Cc-1
    for s in range(2*e+6):
        assert a!=b; a=T(a); b=T(b)
    i=(Cc-91)//144
    M=2**(2*e+2)
    assert i%M==(pow(27,-1,M)*(5*pow(3,-e,M)*2**(2*e-3)-17))%M
    assert v2(17+27*i)==2*e-3
    tot+=1
for e in list(range(2,80))+[100,257,1000,3000]:
    # all n in the residue class mod 864: unique class
    cls=[r for r in range(864) if guards(e,r)]
    assert len(cls)==1
    r=cls[0]; assert r%32==(5*pow(3,-e,32))%32 and r%27==pow(4,-e,27)
    for t in list(range(0,25))+[random.getrandbits(64),random.getrandbits(700),10**40]:
        check(e,r+864*t)
print('members verified',tot)
# first index classes
for e,(res,mod) in zip(range(2,7),[(11,64),(37,256),(669,1024),(1853,4096),(12989,16384)]):
    M=2**(2*e+2); assert M==mod and (pow(27,-1,M)*(5*pow(3,-e,M)*2**(2*e-3)-17))%M==res
for e in range(4,200):
    M=2**(2*e+2); i=(pow(27,-1,M)*(5*pow(3,-e,M)*2**(2*e-3)-17))%M
    assert (i%64==29) if e==4 else (i%128==61)
print('index classes OK')
# converse: every 303 parent with v2(3C-1)=2e+1 and cofactor n with 3^e n=5 mod 32 is in the family (guards are exactly this)
cnt=0
for i in range(0,400000):
    Cc=91+144*i; a=v2(3*Cc-1)
    if a%2==1 and a>=5:
        e=(a-1)//2; n=(3*Cc-1)>>a
        assert (2**(2*e+1)*n)%27==2
        if (3**e*n)%32==5: assert guards(e,n); cnt+=1
        else: assert not guards(e,n)
print('exhaustive i<400000: family members',cnt)
# below the stated range: e=0,1 — merger identity still holds, but C is not a physical 303 parent
for e in (0,1):
    for n in range(1,200000,2):
        if guards(e,n):
            Cc=(2**(2*e+1)*n+1)//3
            w1,y1=word(Cc,2*e+6); w2,y2=word(9*Cc-1,2*e+6)
            assert y1==y2 and w1=='O'+'OH'*e+'HOOHH' and Cc%144!=91
print('e=0,1: same words merge, but C not = 91 mod 144 (so e>=2 is needed only for row membership)')
# off-guard controls: x != 5 mod 32 -> the stated words/merge fail
f=0;g=0
for e in range(2,12):
    for n in range(1,20000,2):
        if (2**(2*e+1)*n)%27==2 and (3**e*n)%32!=5:
            Cc=(2**(2*e+1)*n+1)//3
            w1,y1=word(Cc,2*e+6); w2,y2=word(9*Cc-1,2*e+6)
            g+=1; f+= (y1==y2)
print('off-guard controls',g,'merge at clock 2e+6 in',f)
