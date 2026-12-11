import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fam import *
s=4; word=(1,)*s+(0,)
n0,_=member(word,188,1); dy=n0%4096
terns=[t for t in range(2187) if t%3 and candidate((dy+4096*((t-dy)*pow(4096,-1,2187)%2187)))]
print('s=4 n mod 4096 =',dy,'n mod 64 =',dy%64,'#ternary targets',len(terns),terns[:12])
for r in (0,188):
    t=terns[0]
    n,mod=member(word,r,t); u=(n+1)>>4; U=it(n,5); w=(U+1)>>(r+21); a=2**r*w-1
    print('r',r,'t',t,'bits n',n.bit_length(),'bits w',w.bit_length(),'cand',candidate(n),'ortv',ortv_covered(n),'switch',switch(n),
      'merge',it(n,5+r+125)==it(a,r+104),'a<n',0<a<n,'live',live(n),'U>=2n+1',U>=2*n+1)
    if r==0: print('n =',n,'\nw =',w,'\na =',a)
    x=n; fl=[]
    for i in range(0,5+r+125+1):
        if switch(x) and (x-1)//2<n: fl.append((i,switch(x)))
        x=T(x)
    print('arbitrary-time half-companion hits with companion<n up to merge time:',fl)
    # first time orbit below n
    x=n;i=0
    while x>=n and i<100000: x=T(x);i+=1
    print('first drop below n at time',i)
