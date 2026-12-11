# Validate the counting bound N_K(L) and M(L) against exact enumeration, with toy cutoffs K (the argument is K-generic).
import sys
sys.setrecursionlimit(100000)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
def bank(B,Z,K):
    R=(B+1).bit_length(); 
    for d in range(R):
        N=(Z<<d)+1; p=1
        for h in range(R):
            if N%p: break
            u=N//p; y=(u<<h)-1
            if u>0 and y>0 and K*y<=B: return True
            p*=3
    return False
def search(B,fuel,x,K):
    lim=B//K
    def rec(x,f):
        if 0<x<=lim: return True
        if f==0: return False
        if x*2**f >= (lim+1)*3**f: return False
        if x%3==2 and rec((2*x-1)//3,f-1): return True
        return rec(2*x,f-1)
    return rec(x,fuel)
def NM(L,K):
    fl=K.bit_length()-1; m=L+1-fl
    P3=[3**i for i in range(L+8)]; P2=[2**i for i in range(L+8)]
    Gn,Gd=999*9*K,1000
    row={0:1}; A=[0]*(L+3); c2m=None
    for i in range(1,L+2):
        new={}
        for a,c in row.items():
            for a2 in (a,a+1):
                if 1001*P3[a2]>1000*P2[i]: new[a2]=new.get(a2,0)+c
        row=new; A[i]=sum(c for a,c in row.items() if Gd*P3[a]>=Gn*P2[i])
        if i==m: c2m=dict(row)
    row={0:1}; Wp=[1]+[0]*(L+2)
    for i in range(1,L+2):
        new={}
        for a,c in row.items():
            for a2 in (a,a+1):
                if 9000*P3[a2]>=3996*P2[i]: new[a2]=new.get(a2,0)+c
        row=new; Wp[i]=sum(row.values())
    pre=[1,1,1,0,1,1]; row={0:1}
    for i in range(1,L-1):
        new={}
        for a,c in row.items():
            for a2 in ((a+pre[i-1],) if i<=6 else (a,a+1)):
                if P3[a2]>P2[i]: new[a2]=new.get(a2,0)+c
        row=new
    M=sum(c for a,c in row.items() if P3[a]>=P2[L+3])
    short=sum(A[j]*Wp[m-j] for j in range(1,m+1))
    longs=sum(sum(c for a,c in c2m.items() if Gd*P3[a+j-m]>=Gn*P2[j]) for j in range(m+1,L+2))
    return short+longs+m, M, (short,longs,m)
if __name__=='__main__':
    K=int(sys.argv[1])
    for L in map(int,sys.argv[2:]):
        lo=1<<L; hi=1<<(L+1); B=lo+((10-lo)%144); cnt=acc=accs=accb=0
        while B<hi:
            n=4*B-1
            if n%64==39 and live(n):
                cnt+=1
                a=search(B,L+1,9*B-1,K); b=bank(B,6*B-1,K)
                acc+= (a or b); accs+=a; accb+= (b and not a)
            B+=144
        N,M,parts=NM(L,K)
        print('K',K,'L',L,'|S0_L|',cnt,'>= M',M,cnt>=M,'| accepting',acc,'(search',accs,'bank-only',accb,') <= N',N,acc<=N,parts,flush=True)
