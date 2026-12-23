import random, sys
def lam(x):
    n=len(x)
    def has(L):
        seen=set()
        for i in range(n-L+1):
            s=x[i:i+L]
            if s in seen: return True
            seen.add(s)
        return False
    lo,hi=0,n-1
    while lo<hi:
        mid=(lo+hi+1)//2
        if has(mid): lo=mid
        else: hi=mid-1
    return lo
rng=random.Random(int(sys.argv[2])); bad=0; tot=0; worst=(9,None); mn=99; big=[]
for _ in range(int(sys.argv[1])):
    P,Q=rng.choice([("0","1"),("1","0")])
    first=True
    for step in range(rng.randint(1,6)):
        a=rng.choice([0,0,1,2,3,rng.randint(0,8)]); d=rng.choice([1,1,2,3,rng.randint(1,15)]); b=a+d
        if rng.random()<0.5: A,B=P,Q
        else: A,B=Q,P
        P,Q=A+B*a, A+B*b
        if len(Q)>3000: break
        tot+=1
        L=lam(Q+P); mn=min(mn,2*L-len(Q)); big.append((2*L-len(Q),len(Q))) if len(Q)>40 else None; r=(2*L-(len(Q)-1))/max(1,len(Q))
        if 2*L < len(Q)-1:
            bad+=1
            if bad<=8: print("FAIL |P|=%d |Q|=%d lam(QP)=%d P=%s Q=%s"%(len(P),len(Q),L,P[:60],Q[:80]))
        if r<worst[0]: worst=(r,(len(P),len(Q),L))
print("pairs",tot,"fail",bad,"worst",worst,"min 2lam-|Q|",mn)
print("min 2lam-|Q| among |Q|>40:", min(big) if big else None)
