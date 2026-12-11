import sys; sys.path.insert(0,"<repo>/work/doofus7")
from data import *
import random
def v2(n):
    e=0
    while n%2==0: n//=2;e+=1
    return e
G=[(s,c) for s,c,_ in KNOWN+INT+DIR+VIRT]
def minmod(b0):
    # least E such that b0 mod 2^E differs from every gate (mod 2^min(E,v2 S))
    worst=0
    for S,C in G:
        a=v2(S); d=(b0-C)%2**a
        assert d!=0,(S,C)
        worst=max(worst,v2(d)+1)
    return worst
for h0 in (-17,-9):
    B0=82+288*h0; E=minmod(B0)
    print('h0',h0,'B0',B0,'B mod 2^%d ='%E,B0%2**E,'excludes all',len(G),'gates (ExtraCheap+Interior+Direct+Virtual); h mod 2^%d = %d'%(E-5,h0%2**(E-5)))
img=82+288*4775
E=minmod(img); print('image point parent(4775+8192t) = %d mod 2^18 (const in t); excluded mod 2^%d residue %d'%(img%2**18,E,img%2**E))
# direct integer replay incl. Called with Foot ignored (superset), random members
def inlow_super(b): return any(b%S==C%S for S,C in G)
random.seed(7)
for h0,k in ((-17,13),(-9,12)):
    bad=0
    for _ in range(20000):
        h=h0%2**k+2**k*random.randrange(2**random.randrange(1,200))
        b=82+288*h
        if inlow_super(b): bad+=1
        if h%1728==1007:
            t=(h-1007)//1728
            if inlow_super(82+288*(4775+8192*t)): bad+=1
        assert h%288!=127
    print('h0',h0,'shell',k,'random members in Floor superset:',bad,'of 20000')
    # sharpness: one shell lower
    k2=k-1; hit=0
    for _ in range(20000):
        h=h0%2**k2+2**k2*random.randrange(2**60)
        if inlow_super(82+288*h): hit+=1
    print('   shell',k2,'superset hits',hit)
# positive control: gate members are detected
print('control',all(inlow_super(C+S*random.randrange(10**6)) for S,C in G))
