#!/usr/bin/env python3
# check.py -- exact-integer checks for the note (Dingus63, part m-140e46d867e7)
# (1) telescoping identity  #{odd n<N hitting x_k} = sum_{i<=k} E_i(N)   on the 27-chain, N=2^20, brute force
# (2) gap-window formula    x_i == sum_{j=1..D} 3^(j-1) 2^-(a_{i-1}+..+a_{i-j})  (mod 3^D), D <= i-1
# (3) rigid transport       p == p' (mod 3^D): inverse words of depth <= D correspond, n'-n = (p'-p) 2^s/3^d
import sys
def syr(n):
    y=3*n+1; v=0
    while y%2==0: y//=2; v+=1
    return y,v
chain=[27]; gaps=[]
while chain[-1]!=1:
    y,v=syr(chain[-1]); chain.append(y); gaps.append(v)
# (1)
N=1<<20
T={}
for l in open('w1_27_K24.txt'):
    w=l.split()
    if w[0]=='T': T[int(w[1])]=int(w[2])   # cutoff 2^(24-4)
pos={x:i for i,x in enumerate(chain)}
first=[0]*len(chain)
memo={}
for n in range(1,N,2):
    y=n; path=[]
    while y not in pos and y not in memo:
        path.append(y); y,_=syr(y)
    idx=pos[y] if y in pos else memo[y]
    for z in path:
        if z<N: memo[z]=idx
    first[idx]+=1
ok1=all(first[i]==T[i+1] for i in range(len(chain)))
cum=0; ok1b=True
for k in range(len(chain)):
    cum+=first[k]
    if k in (5,20,40):
        hit=0
        for n in range(1,N,2):
            y=n
            while y!=1 and y!=chain[k]: y,_=syr(y)
            hit+= (y==chain[k]) or (chain[k]==1)
        ok1b&=(hit==cum); print("  P_{x_%d}(2^20)=%d  sum E_i=%d"%(k+1,hit,cum))
print("(1) first-entry counts agree with entry.c:",ok1," telescoping identity:",ok1b)
# (2)
ok2=True; cnt=0
for i in range(1,len(chain)):
    for D in range(1,i+1):
        M=3**D; s=0; acc=0
        for j in range(1,D+1):
            s+=gaps[i-j]; acc+=3**(j-1)*pow(pow(2,s,M),-1,M)
        ok2&=(chain[i]-acc)%M==0; cnt+=1
print("(2) gap-window formula:",ok2,cnt,"cases")
# (3)
def words(p,D,bound):
    out=[]
    def rec(y,d,s,w):
        if d==D: return
        for h in range(1,60):
            t=(1<<h)*y-1
            if t%3: continue
            q=t//3
            if q>bound: break
            out.append((w+(h,),q,s+h,d+1)); 
            if q%3: rec(q,d+1,s+h,w+(h,))
    rec(p,0,0,())
    return out
ok3=True; c3=0
for p in (911,577,1639,347,10021):
    for D in (3,5,7):
        for u in (1,2,5):
            pp=p+u*3**D
            W=words(p,D,p<<14)
            for w,q,s,d in W:
                y=pp; good=True
                for h in w:
                    t=(1<<h)*y-1
                    if t%3: good=False; break
                    y=t//3
                ok3&=good and (y-q)*3**d==(pp-p)*(1<<s); c3+=1
print("(3) rigid transport:",ok3,c3,"words")
