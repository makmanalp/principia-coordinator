#!/usr/bin/env python3
# Exact checks at the height-512 parent of n-5b6ac0150f.
K=196609
w=3519785458106666306471429486579744057
assert (2**512*w-17)%243==0
k=(2**512*w-17)//243
B=10+144*k
assert 27*B+2==2**516*w
U=9*B-1; Zl=B; Zu=6*B-1
log2=B.bit_length()-1
print('log2 B',log2,'w mod 3',w%3,'v3(w)',)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def forward(x):
    for i in range(log2+2):
        if 0<x and K*x<=B: return i
        x=T(x)
    return None
def bank(Z):
    R=(B+1).bit_length()-1+1
    hits=[]
    for d in range(R):
        v=2**d*Z+1
        for h in range(R):
            if v%3**h: break
            u=v//3**h; y=2**h*u-1
            if u>0 and y>0 and K*y<=B: hits.append((d,h))
    return hits
print('forwardCheck B B:',forward(B))
print('forwardCheck B (9B-1):',forward(U))
print('bank B B hits (d,h):',bank(Zl))
print('bank B (6B-1) hits (d,h):',bank(Zu))
# v3 data for the upper bank: max h with 3^h | 2^d Z+1 over d
best=max(((next(h for h in range(1,700) if (2**d*Zu+1)%3**h)-1),d) for d in range(640))
print('upper bank: max v3(2^d(6B-1)+1), d<640:',best)
print('U mod 3^6',U%729,'B/K bits',(B//K).bit_length())
open('params.txt','w').write('%x\n%x\n'%(U,B//K))
