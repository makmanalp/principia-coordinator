import sys; sys.path.insert(0,"<repo>/work/jester7")
from ap import *
B0,BS=65170,147456
FB=json.load(open('FB.json'))
def f23(n):
    a=0;b=0
    while n%2==0: n//=2;a+=1
    while n%3==0: n//=3;b+=1
    return f"2^{a}3^{b}"+("" if n==1 else f"*{n}")
gates=[(n,i,C,S) for n,f in FOOT.items() for i,(C,S) in enumerate(f)]
TICK={}
for ns in ('Row314IndependentOwnOne','Row314JointOwnOne','Row314DeepStableOwnOne','Row314StableOwnOne'):
    TICK[ns]=[(k,j,C,S) for k,f in lists(ns).items() for j,(C,S) in enumerate(f)]
REC=[(k,j,C,S) for k,f in lists('Row314JointInterior').items() for j,(C,S) in enumerate(f)]
WIDE=[(k,j,C,S) for k,f in lists('Row314WideSix').items() for j,(C,S) in enumerate(f)]
print('receipts',len(REC))
# direct / transition targets on B
print('DirectImages meeting B:',[(r,solve(B0,BS,*r)) for r in DIR if solve(B0,BS,*r)])
print('Receipt forms meeting B:',[(k,j,C,S,solve(B0,BS,C,S)) for k,j,C,S in REC if solve(B0,BS,C,S)])
print('WideSix gates meeting B:',[(k,j,C,S,solve(B0,BS,C,S)) for k,j,C,S in WIDE if solve(B0,BS,C,S)])
out=[]
for n,i,C,S,(r,m) in FB:
    books=[(fc,fs) for fc,fs,nm in CAT if nm==n]
    # t=r+m s ; tau=(B0+BS*t-C)/S
    tau0=(B0+BS*r-C)//S; assert (B0+BS*r-C)%S==0
    dt=BS*m//S
    print(f'== {n}[{i}] gate C={C} S={f23(S)} t={r} mod {f23(m)}; tau={tau0}+{dt}s; books {books}; tau0>=0:{tau0>=0}')
    for fc,fs in books:
        b0=fc+fs*tau0; bs=fs*dt
        print(f'   buyer b={b0}+{f23(bs)}*s  b0%4608={b0%4608} bs%4608={bs%4608}')
        hits=[]
        for C2,S2 in SIXIM:
            c=solve(b0,bs,C2,S2)
            if c: hits.append(('SixImages',C2,S2,c))
        for n2,j,C2,S2 in gates:
            c=solve(b0,bs,C2,S2)
            if c: hits.append(('EdgeTarget',n2,j,C2,f23(S2),c))
        for ns,T in TICK.items():
            hh=[(ns,k,j,C2,f23(S2),solve(b0,bs,C2,S2)) for k,j,C2,S2 in T if solve(b0,bs,C2,S2)]
            hits+=hh[:4]
            if len(hh)>4: hits.append((ns,'...',len(hh)))
        print('     CheapSix candidates:',hits)
        out.append((n,i,C,S,r,m,fc,fs,b0,bs,hits))
