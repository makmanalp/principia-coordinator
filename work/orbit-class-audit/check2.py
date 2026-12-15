# python3 -I check2.py d p e f rho_num rho_den wfile : exact test of inequality (2), reversed edges, bigints (own code)
import sys, struct, hashlib
d,p,e,f,rn,rd=map(int,sys.argv[1:7]); wf=sys.argv[7]
K=10**8; M=3**d; M3=3*M
data=open(wf,'rb').read(); print('sha',hashlib.sha256(data).hexdigest()[:16])
units=[j for j in range(M) if j%3]
ws=struct.unpack('<%dq'%len(units),data); w=[0]*M
for j,x in zip(units,ws): w[j]=x
raw=[0]*M3; cnt=[0]*M3
for a in range(1,19):
    c=int(round(K*(3/2**a)**(e/f)))
    while 2**(a*e)*c**f>3**e*K**f: c-=1
    while 2**(a*e)*(c+1)**f<=3**e*K**f: c+=1
    assert 2**(a*e)*c**f<=3**e*K**f<2**(a*e)*(c+1)**f      # c/K <= (3/2^a)^s
    inv=pow(2**a,-1,M3)
    for x in units:
        z=(3*x+1)*inv%M3
        raw[z]+=c*w[x]; cnt[z]+=1
        # the edge is the definition: 2^a z = 3x+1 mod 3M, so z is a unit, 2^a z = 4,7 mod 9 and R_a(z)=x mod M
assert all(cnt[z]==(6 if z%3 else 0) for z in range(M3))
mingap=None; bad=0
for j in units:
    A,B,C=raw[j],raw[j+M],raw[j+2*M]
    lhs=3*(A*B*C)**p*rd**p
    D=(K*rn*w[j])**p*((A*B)**p+(B*C)**p+(C*A)**p)
    if not (A>0 and B>0 and C>0 and lhs>D): bad+=1
    g=(10**9*(lhs-D))//D
    if mingap is None or g<mingap: mingap=g; mj=j
print('d',d,'lifts',3*len(units),'bad',bad,'min rel gap',mingap,'at j',mj)
