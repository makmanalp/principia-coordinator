"""For a positive integer B (any residue), build ONE word, using only T-moves and Low0 gates
(C = 10 mod 288), that composes identically to x -> 9x-1 and is legal on the whole class
B' = B mod 2^N (every 3-adic residue).  Exact affine-ray check: (a,b) means a+b*t for all t>=0."""
import sys
flip=dict(zip('HDOIGR','DHIORG'))
def rev(s): return ''.join(flip[c] for c in s[::-1])
def fwd(n):
    w=''
    while n!=1:
        if n&1: n=(3*n+1)//2; w+='O'
        else: n//=2; w+='H'
    return w
def h(w): return 2*w.count('O')-len(w)          # h(3^x 2^-z)=2x-z ; kernel <3/4>
def run(x,word):
    a,b=x; gates=0
    for c in word:
        if c=='H': assert a%2==0 and b%2==0; a,b=a//2,b//2
        elif c=='O': assert a%2==1 and b%2==0; a,b=(3*a+1)//2,3*b//2
        elif c=='D': a,b=2*a,2*b
        elif c=='I':
            assert a%3==2 and b%3==0; a,b=(2*a-1)//3,2*b//3
            assert a%2==1 and b%2==0
        elif c=='G':
            assert a%288==10 and b%288==0; a,b=9*a-1,9*b; gates+=1
        elif c=='R':
            assert (a+1)%9==0 and b%9==0; a,b=(a+1)//9,b//9
            assert a%288==10 and b%288==0; gates+=1
        assert a>0 and b>=0
    return (a,b),gates
C1,C2=10,586
L1=rev(fwd(C1))+'G'+fwd(9*C1-1); L2=rev(fwd(C2))+'G'+fwd(9*C2-1)
g1,g2=4+h(fwd(9*C1-1))-h(fwd(C1)), 4+h(fwd(9*C2-1))-h(fwd(C2))
assert (g1,g2)==(4,5)
def word(B):
    FB,FY=fwd(B),fwd(9*B-1)
    g=4+h(FY)-h(FB)                       # need loops with total h = g : -g*L1 + g*L2
    loops=(rev(L1)*g+L2*g) if g>=0 else (L1*(-g)+rev(L2)*(-g))
    core=FB+loops+rev(FY)
    # exponents of the multiplier of core: must be 9*(3/4)^(-m)
    x=core.count('O')+2*core.count('G')-core.count('I')-2*core.count('R')
    m=2-x                                  # need m extra net (OH) loops
    M=6+abs(m)+ (abs(g)*(len(L1)+len(L2)))  # pump: generous 3-adic precision
    assert M+m>=0
    W=FB+'OH'*(M+m)+loops+rev('OH'*M)+rev(FY)
    return W,g
def need_bits(W):
    lo=0;e=0
    for c in W:
        e+={'H':-1,'O':-1,'D':1,'I':1,'G':0,'R':0}[c]; lo=min(lo,e)
    return -lo+6
for B in [int(s) for s in sys.argv[1:]]:
    W,g=word(B); N=need_bits(W)
    end,gates=run((B,2**N),W)
    assert end==(9*B-1,9*2**N),end
    f=(27*B+2); ht=None
    if B%144==10: q=f//16; ht=(q&-q).bit_length()-1
    print(f'B={B} height={ht} g={g} len={len(W)} gates={gates} N={N}: OK  9x-1 on all B\'=B mod 2^{N}')
