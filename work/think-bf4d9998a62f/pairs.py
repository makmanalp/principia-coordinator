# enumerate coincidence pairs (w1,w2): same length L, C equal, #O(w2)-#O(w1)=k>=7; words as strings, letter i applied i-th.
import sys
Lmax=int(sys.argv[1]); KMIN=int(sys.argv[2])
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def itin(u,L):   # u-coordinate itinerary of x=u-1: H if x even, O if x odd
    x=u-1; s=''
    for _ in range(L):
        s+='H' if x%2==0 else 'O'; x=T(x)
    return s,x+1
def cls(w):  # residue of u mod 2^L with itinerary w (u-coords)
    L=len(w)
    # brute by lifting bit by bit
    r=0
    for j in range(1,L+1):
        for b in (0,1):
            c=r+(b<<(j-1))
            if itin(c+(1<<(L+2)) ,j)[0]==w[:j]: r=c;break
    return r
lay={0:[(0,'')]}
found=[]
for L in range(Lmax):
    new={}
    for C,lst in lay.items():
        for a,w in lst:
            new.setdefault(3*C,[]).append((a+1,w+'O'))
            new.setdefault(C+(1<<L),[]).append((a,w+'H'))
    lay=new
    for C,lst in lay.items():
        if len(lst)>1:
            for a1,w1 in lst:
                for a2,w2 in lst:
                    if a2-a1>=KMIN and w1[-1]!=w2[-1]:   # minimal: no common last letter
                        found.append((L+1,a2-a1,w1,w2,C))
print(len(found),'minimal pairs with gap >=',KMIN,'up to L=',Lmax)
import random
tot={}
for L,k,w1,w2,C in found:
    r1=cls(w1); ok=True
    for t in range(20):
        N=random.randrange(1,10**30)
        # force 3^k N = r1 mod 2^L
        N=(r1*pow(3**k,-1,1<<L))%(1<<L)+(N<<L)
        A=3**k*N
        s1,z1=itin(A,L); s2,z2=itin(N,L)
        ok&=(s1==w1 and s2==w2 and z1==z2)
    prof=w1.startswith('HHO')
    tot[(k,prof)]=tot.get((k,prof),0)+2.0**(-L)
    if L<=20 or (prof and L<=21): print(L,k,w1,w2,'A mod 2^L =',r1,'verified' if ok else 'FAIL','profile(HHO)' if prof else '')
print(tot)
