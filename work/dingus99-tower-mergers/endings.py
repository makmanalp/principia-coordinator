import sys; sys.path.insert(0,"."); from fam import *
from itertools import product
def beta(W):
    b=0
    for p,c in enumerate(W):
        if c=='1': b=3*b+2**p
    return b
def decode(b,l,i):
    if b<0: return None
    w=['0']*l
    for q in range(i):
        if b<=0: return None
        p=(b & -b).bit_length()-1
        if p>=l or w[p]=='1': return None
        w[p]='1'; b-=3**(i-1-q)*2**p
    return ''.join(w) if b==0 else None
RQ={}
def rq(l):
    if l not in RQ:
        RQ[l]=[('1'+''.join(t)) for t in product('01',repeat=l-1)]
        RQ[l]=[(W,beta(W),W.count('1')) for W in RQ[l]]
    return RQ[l]
def mergers(s,e,L0,extra=12):
    """all mergers of cell s whose formal ending has length <= L0; returns list (j,V,Vp)"""
    M=(1+e)*3**s+1; r=s; c=0; v=[]; out=[]; post=0
    while True:
        t=len(v)
        if r<=L0:
            for l in range(1,L0+1):
                for W,bq,iq in rq(l):
                    iP=iq+s-c
                    if iP<r or iP>l or iP<0: continue
                    RP=decode(bq-3**(iP-r)*M,l,iP)
                    if RP is not None:
                        out.append((t+l,''.join(v)+RP,'0'*t+W))
        if r==0:
            post+=1
            if post>extra or c>s+L0: break
        if M%2==0: M//=2; v.append('0')
        else:
            if r>0: M=(M+3**(r-1))//2; r-=1
            else: M=(3*M+1)//2
            c+=1; v.append('1')
    return out
if __name__=="__main__":
    S=int(sys.argv[1]); L0=int(sys.argv[2])
    # cross-check against brute force list out20.txt (e=0) for s<=7
    bf={}
    for line in open('out20.txt'):
        p=line.split(); s=int(p[0][2:]); j=int(p[1][2:]); V=p[4][2:]; Vp=p[5][3:]
        bf.setdefault(s,set()).add((j,V,Vp))
    for s in range(1,8):
        mine=set(x for x in mergers(s,0,L0) if x[0]<=20)
        short=set(x for x in bf[s] if (x[0]-len(x[2])+len(x[2].lstrip('0')))<=L0)  # ending length = j - leading zeros of V'
        print("s",s,"brute(ending<=L0)",len(short),"mine",len(mine),"mine subset of brute",mine<=bf[s],"brute-short subset of mine",short<=mine)
    cov={0:0,1:0}; fails=0; tot=0; firstj={}
    for e in (0,1):
        for s in range(5,S+1):
            ms=mergers(s,e,L0)
            if ms:
                cov[e]+=1
                j,V,Vp=min(ms); firstj[(s,e)]=j
                n=s-5; w0=wclass(n,e,V); tot+=1
                if not replay(n,e,j,w0): fails+=1; print("REPLAY FAIL",s,e,j,V,Vp)
    print("cells 5..%d with a merger of ending length <=%d: e=0 %d, e=1 %d of %d; replay fails %d of %d"%(S,L0,cov[0],cov[1],S-4,fails,tot))
    print("uncovered e=0:",[s for s in range(5,S+1) if (s,0) not in firstj][:60])
