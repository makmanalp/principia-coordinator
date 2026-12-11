# Exact checker for ExactEvenGateCriterion arms on B = 2^483 z - D (z%9==8).
from math import log2
D303=596135824484527865051498132901
D314=198711941494842621683832655278
W5=24583*2308*3073*3641**2
RATE=2097152000*W5
FEE=RATE*196609
ROWS={303:(D303,81000),314:(D314,243000)}
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def last(x): return 10+288*((196609*x-11)//288)
def B_of(row,z,a=483): return (1<<a)*z-ROWS[row][0]
def arm(row,B,n,full=False):
    """first clock j<=max(768,log2 B) with 0<x and RATE*last(x)<W(B); None if none"""
    tar=ROWS[row][1]; lim=max(768,B.bit_length()-1); x=n; WB=tar*B
    for j in range(lim+1):
        if x>0 and RATE*last(x)<WB: return j
        x=T(x)
    return None
def contact(B):
    lim=max(768,B.bit_length()-1); x=B; y=9*B-1
    for j in range(lim+1):
        if x==y: return j
        x=T(x); y=T(y)
    return None
def accepts(row,z):
    B=B_of(row,z); return arm(row,B,B), arm(row,B,9*B-1)
if __name__=="__main__":
    print("log2(81000/FEE)=",log2(81000)-log2(FEE),"log2(243000/FEE)=",log2(243000)-log2(FEE))
    for row in (303,314):
        D,tar=ROWS[row]
        assert (B_of(row,8)%1152)==(91 if row==303 else 82)
        # signed trajectory of -D and -(9D+1): magnitude and ratio
        for name,d in (("lower",D),("upper",9*D+1)):
            x=-d; best=[]
            for j in range(0,484):
                x=T(x) if True else x
            print(row,name,"signed value at 483:",x, "at 484:",T(x))
