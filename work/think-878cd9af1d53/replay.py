"""Independent concrete-integer replay of the n-ea8adde413 high-height ladder.
Words come from the published checker; execution and all legality tests are ours,
on actual integers (no rays). Verifies: B(f) --word--> 9B(f)-1 using only Collatz
edges and Low gates (helper k' even or k'=1 mod 8), for sampled f with 2^25 | f.
"""
import random, sys
sys.path.insert(0,'.')
import checker as ck
def low(C):
    if C%144!=10: return False
    k=(C-10)//144
    return k>=0 and (k%2==0 or k%8==1)
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def ex(x,word,stat):
    for c in word:
        assert x>0
        if c=='H':
            assert x%2==0; x//=2
        elif c=='O':
            assert x%2==1; x=(3*x+1)//2
        elif c=='D':
            y=2*x; assert T(y)==x; x=y
        elif c=='I':
            assert (2*x-1)%3==0; y=(2*x-1)//3; assert y>0 and T(y)==x; x=y
        elif c=='G':
            assert low(x); stat[0]+=1; x=9*x-1
        elif c=='R':
            assert (x+1)%9==0; x=(x+1)//9; assert low(x); stat[0]+=1
        else: raise AssertionError
    return x
LO=ck.LOW_B+ck.reverse(ck.QUARTER)*81+ck.reverse(ck.LOW_B)
def HI(f):
    return 'OHOO'+''.join(ck.reverse(ck.phase_word(f*pow(2,j,81)%81)[0]) for j in range(324))+ck.reverse('OHOO')
OLD=ck.LOW_B+ck.HALF*6+ck.reverse(ck.LOW_C)+'G'+ck.UP_C+ck.reverse('OH')
M=3**12
def B(f):
    assert (16*f-2)%27==0; return (16*f-2)//27
def prove(f):
    """full path B(f) -> 9B(f)-1; returns gates used"""
    stat=[0]; fs=[f]
    while fs[-1]%M!=214100 or len(fs)==1:
        fs.append(fs[-1]<<324)
    x=B(f)
    for g in fs[:-1]:
        x=ex(x,LO,stat); assert x==B(g<<324)
    x=ex(x,OLD,stat); assert x==9*B(fs[-1])-1
    for g in reversed(fs[:-1]):
        x=ex(x,ck.reverse(HI(g)),stat); assert x==9*B(g)-1
    return stat[0],len(fs)-1
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
inv=pow(2,-324,M); n=0
for t in (1,1,1,2,2,3):
    for h in (25,26,27,31,40):
        r=214100*pow(inv,t,M)%M           # residue of f mod 3^12 landing after t expansions
        # f = 2^h * m, m odd, f = r mod 3^12
        m0=r*pow(2,-h,M)%M
        m=m0+M*random.randrange(0,2**random.choice([1,40,200]))
        if m%2==0: m+=M
        f=m<<h
        assert f%243==17 and f%M==r
        g,tt=prove(f); assert tt==t; n+=1
        print('ok h=%d t=%d bits(f)=%d gates=%d'%(h,t,f.bit_length(),g)); sys.stdout.flush()
# sharpness sanity: height 24 must be rejected by some legality test
try:
    m=(214100*inv%M)*pow(2,-24,M)%M
    if m%2==0: m+=M
    prove(m<<24); print('height 24 unexpectedly passes')
except AssertionError: print('height 24 rejected (as expected: guard is 25)')
print('replayed',n)
