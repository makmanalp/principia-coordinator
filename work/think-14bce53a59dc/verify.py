# Exact replay of a uniform move word on B = 2^a z - D, both on affine forms (all z) and on concrete integers.
import sys, random, itertools
from gate import *
MULT=2097152000*152*W5      # EvenCoverActualParent.multiplier: W c <= MULT*c  (cap)
def parse(w):  # "F461 O1 E1 N1 F9"
    return ''.join(t[0]*int(t[1:]) for t in w.split())
def affine(row,arm,a,word):
    """track x = A z - d symbolically; return list of (move,A,d) and the side conditions (all z>=1).
    Every check is a statement about integers A,d only, so it holds for every z."""
    D,tar=ROWS[row]
    i,c,d=(a,0,D) if arm=="lower" else (a,2,9*D+1)
    cap=tar*(1<<a)          # W(B)=tar*B, B=2^a z-D ; inequality K*(A z-d) < tar*B for all z>=1 follows from K*A+tar*D <= cap (and d>=0)
    sites=[]
    for m in word:
        A=(1<<i)*3**c
        if m=='F':
            assert i>=1
            if d%2==0: i,d=i-1,d//2
            else: i,c,d=i-1,c+1,(3*d-1)//2
        elif m=='E': i,d=i+1,2*d
        elif m=='O':
            assert c>=1 and d%3==1; i,c,d=i+1,c-1,(2*d+1)//3
        elif m=='N':
            assert c>=4 and d%81==73
            c,d=c-2,(d-1)//9
            An=(1<<i)*3**c
            assert MULT*An+tar*D<=cap, "nine-down site too expensive"   # => W(n)<=MULT*n<tar*B=W(B)
            assert d%9==8
            sites.append(('N',i,c,d))
        elif m=='U':
            assert c>=2 and d%9==8
            assert MULT*A+tar*D<=cap
            sites.append(('U',i,c,d)); c,d=c+2,9*d+1
        assert d>=1
    A=(1<<i)*3**c
    assert A>d, "positivity at z>=1"
    assert FEE*A+tar*D<=cap, "final wallet margin"      # => (budget/152)*x <= W(B)
    return (i,c,d),sites
def concrete(row,arm,a,word,z):
    D,tar=ROWS[row]; B=(1<<a)*z-D; assert B>0
    x=B if arm=="lower" else 9*B-1
    for m in word:
        if m=='F': x=T(x)
        elif m=='E': x=2*x
        elif m=='O':
            assert x%3==2; y=(2*x-1)//3; assert y%2==1 and T(y)==x; x=y
        elif m=='N':
            assert x%81==8; n=(x+1)//9; assert n%9==1 and n>0 and MULT*n<tar*B; x=n
        elif m=='U':
            assert x%9==1 and MULT*x<tar*B; x=9*x-1
        assert x>0
    assert RATE*last(x)<tar*B and FEE*x<=tar*B
    return x
if __name__=="__main__":
    row=int(sys.argv[1]); arm=sys.argv[2]; a=int(sys.argv[3]); word=parse(sys.argv[4])
    end,sites=affine(row,arm,a,word)
    print(f"row {row} {arm} a={a}: affine OK; end x = 2^{end[0]}*3^{end[1]}*z - {end[2]}; nine sites:",sites)
    random.seed(1); zs=list(range(1,200))+[random.getrandbits(k)|1 for k in (10,64,300,900) for _ in range(20)]+[random.getrandbits(k)*2+2 for k in (64,300) for _ in range(20)]
    for z in zs: concrete(row,arm,a,word,z)
    print("  concrete replay OK on",len(zs),"values of z (all residues mod 9, odd and even)")
