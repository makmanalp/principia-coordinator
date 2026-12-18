import sys, re
sys.path.insert(0,'<repo>/work/audit-R3')
sys.path.insert(0,'<repo>/work/tower21-low')
import tl
from tl import *
from decode import load
rays=load(tl.LEAN)
src=open(tl.LEAN).read()
i=src.index('def chunks'); j=src.index('private def digit')
chunks=[(int(a),int(b),c) for a,b,c in re.findall(r'\((\d+),(\d+),"([^"]*)"\)',src[i:j])]
starts=[]; pos=2
for ci,(cnt,_,_) in enumerate(chunks):
    starts.append(pos); pos+=cnt
def chunk_of(idx):
    for ci,s in enumerate(starts):
        if s<=idx<s+chunks[ci][0]: return ci
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def slope(i,x):
    o=0
    for _ in range(i):
        o+=x%2; x=T(x)
    return 3**o
for (h,s,R,idx) in [(9,24,16210123,12177),(10,24,13908171,3264),(15,52,62793962168989,13203)]:
    sb,ss,pb,ps=rays[idx]; ci=chunk_of(idx)
    k0,w0=k_class(h,s,R)
    m=(h-2)//2
    r=[c for c in certs(h,s,R,load_rays()) if c['ray']==idx][0]
    t0,M,N,a,v=r['t0'],r['M'],r['N'],r['a'],r['v']
    assert ss*M==2**a*v and N==sb+ss*t0
    pre=all(2**i<=slope(i,N) for i in range(a+1))
    C=1
    while N+2*2**a*v>2**(a+C): C+=1
    e=0
    while 2**(e+1+C)>3**(e+1): e+=1
    rho=0
    while not (pb+ps*t0<=2**(a+rho) and ps*M<=2**(a+rho)): rho+=1
    P0=pb+ps*t0; kk=(P0-10)//144
    assert (243*kk+17)%2**h==0
    w=(243*kk+17)//2**h
    assert (3**m*w)%2**s==R and pb%144==10 and ps%144==0
    # k-stride: parent stride*M /144 ; w stride
    print(dict(h=h,idx=idx,ray=(sb,ss,pb,ps),chunk=ci,t0=t0,M=M,N=N,a=a,v=v,pre=pre,C=C,e=e,rho=rho,g=a+e+rho+8,k0=kk,w0=w,kstr=ps*M//144,wstr=243*ps*M//144//2**h,P0=P0))
print("----")
for (h,s,R,idx) in [(9,24,16210123,12177),(10,24,13908171,3264),(15,52,62793962168989,13203)]:
    sb,ss,pb,ps=rays[idx]; m=(h-2)//2
    r=[c for c in certs(h,s,R,load_rays()) if c['ray']==idx][0]
    t0,M,N,a,v=r['t0'],r['M'],r['N'],r['a'],r['v']
    P0=pb+ps*t0; P=ps*M; k0=(P0-10)//144; K=P//144; w0=(243*k0+17)>>h; W=243*K>>h
    assert 243*K==W<<h and (3**m*W)%(1<<s)==0
    print(h, "P0",P0,"P",P,"k0",k0,"K",K,"w0",w0,"W",W,"d",3**m*W>>s, "M=2^",M.bit_length()-1)
