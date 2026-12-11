# Exact-integer replay of the one-clock lemma on coalesced C2 cylinders.
import re,sys,random
from fractions import Fraction
src=open(sys.argv[1]).read()
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def size(n): return n.bit_length()
def live(B):
    n=4*B-1; x=n
    for _ in range(size(n)+1):   # drops n (size n) n checks x_0..x_size
        if 0<x<n: return False
        x=T(x)
    return True
def lift(r,J,w):
    # B = r + 2^J s (s < 2^len(w)) such that letters J..J+len(w)-1 of B are w
    x=r; o=0
    for _ in range(J):
        if x%2: x=(3*x+1)//2; o+=1
        else: x//=2
    # T^J(r+2^J s)= x + 3^o s ; choose s bit by bit
    s=0; coef=3**o; cur=x; bit=0
    for letter in w:
        if (cur%2)!=letter:
            s+= 1<<bit; cur+=coef
        if cur%2: cur=(3*cur+1)//2; coef=coef*3
        else: cur//=2
        # coef*(2^bit+1 ...)/2 : next s-bit contributes coef (after dividing by 2 the factor 2^(bit+1) cancels)
        bit+=1
    return r+(s<<J)
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 1)
for name,J in (("r901",901),("r2001",2001)):
    r=int(re.search(r'def %s : ℕ := (0x[0-9a-f]+)'%name,src).group(1),16)
    # class-level table for d<J
    x=r;o=0;small=[];resid=[]
    for d in range(1,J):
        if x%2: x=(3*x+1)//2;o+=1
        else: x//=2
        if Fraction(3**o,2**d)<2:
            small.append(d)
            assert J-d>=12
            if x%4096==1370: resid.append(d)
    print(name,"d<J with 3^o/2^d<2:",small,"; of these with T^dB=1370 mod 4096:",resid)
    D0=max(small)
    tested=0;fails=0;livecnt=0
    for L in (J+60,J+150,J+400,J+1000):
        for trial in range(400):
            m=L-J
            w=[1 if random.random()<0.72 else 0 for _ in range(m)]
            B=lift(r,J,w)
            assert B%2**J==r
            # check the lift realises w
            if trial<3:
                y=B
                for _ in range(J): y=T(y)
                for letter in w:
                    assert y%2==letter; y=T(y)
            tested+=1
            if not live(B): continue
            livecnt+=1
            n=4*B-1; x=B; hor=size(n)-2
            for d in range(1,hor+1):
                x=T(x)
                ok = (x>=2*B) if d>D0 else (x>=2*B or x%4096!=1370 or True)
                if d>D0 and not x>=2*B: fails+=1
                if d<=D0 and (B < 2*x and x < 2*B) and x%4096==1370: fails+=1
                if d>=J and not x>=4*B-1: fails+=1
    print(name,"lifts",tested,"live",livecnt,"violations",fails)
