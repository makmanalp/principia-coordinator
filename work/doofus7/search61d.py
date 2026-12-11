import sys; sys.path.insert(0,"<repo>/work/doofus7")
import math,json,time
from data import *
from verify61 import cell
CB=int(sys.argv[1]); B0=-110; cap=30; e3=1; KMAX=int(sys.argv[2]); MMAX=(KMAX-20)//11+1; tot=0
def v(n,p):
    e=0
    while n%p==0: n//=p; e+=1
    return e
gates=set((S,C,'I:'+nm) for S,C,nm in INT)|set((S,C,'D') for S,C,nm in DIR)|set((S,C,'V:'+nm) for S,C,nm in VIRT)
CYC={}
for rep,cyc in ((-1,[-1]),(-10,[-10,-5,-7]),(-136,[-136,-68,-34,-17,-25,-37,-55,-82,-41,-61,-91])):
    L=len(cyc); 
    # steps from x to rep going forward, and odd count
    for i,x in enumerate(cyc):
        n=(L-i)%L; o=sum(y%2 for y in cyc[i:]) if i else 0
        CYC[x]=(rep,n,o)
LAP={-1:(1,1),-10:(3,2),-136:(11,7)}
def tc(x,lim=400):
    n=o=0
    while x not in CYC:
        o+=x&1; x=x>>1 if not x&1 else (3*x+1)>>1; n+=1
        if n>lim: return None
    rep,n2,o2=CYC[x]
    return (rep,n+n2,o+o2)
lg=math.log2(3)
a=tc(B0); b=tc(9*B0-1)
L1,o1=LAP[a[0]]
out=open('s61d.out','a'); t0=time.time(); found=[]
for gi,(S,C,kind) in enumerate(sorted(gates)):
  for jj in (0,1,2):
      g=math.gcd(S,2304)
      if (C-2098)%g: continue
      b3=v(S,3); M=S//g*2304; smax=(e3-b3) if jj==0 else 2-b3
      c=C
      if jj:
          if b3<1: continue
          tgt=(C+jj*3**(b3-1))%3**b3
          A2=2**v(S,2); c=C+A2*(((tgt-C)*pow(A2,-1,3**b3))%3**b3)
          c%=S
      if jj==0:
          while c%2304!=2098: c+=S
      else:
          if v(S,2)<8 or c%256!=2098%256: continue
          M=S
      c0=c%M-M
      N=(2**CB)//M+2; tot+=N
      for t in range(N):
          if jj or ((c0-82)//288)%32768!=20871:
              A=tc(c0)
              if A and A[0]==a[0]:
                  Bb=tc(9*c0-1)
                  if Bb and Bb[0]==b[0]:
                      n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
                      r1,r2=n2-n1,s2-s1
                      if r1%L1==0 and r2%o1==0 and r1//L1==r2//o1:
                          n,s=n1,s1
                          # all lap shifts with s<=smax and ratio<cap
                          m0=-((smax-s)//o1) if s>smax else -((smax-s)//o1)
                          n-=m0*L1; s-=m0*o1
                          mm=m0
                          while mm<=MMAX and n>=0 and n-s*lg<cap and s<=smax:
                              if s<=0 and (jj==0 or (s==2-b3 and (-jj*(1 if n%2==0 else 2))%3==0 )) :
                                  for k in (KMAX,):
                                      r=cell(c0,n,s,k)
                                      if r:
                                          kk=k
                                          while kk>3 and cell(c0,n,s,kk-1): kk-=1
                                          found.append((jj,kk,round(n-s*lg,2),c0,n,s,kind,S,C)); print(found[-1],file=out,flush=True)
                              n-=L1; s-=o1; mm+=1
          c0-=M
  if gi%50==0: print('#gate',gi,'t',round(time.time()-t0),file=out,flush=True)
print('#done anchors',tot,len(found),sorted(found)[:10],file=out,flush=True)
