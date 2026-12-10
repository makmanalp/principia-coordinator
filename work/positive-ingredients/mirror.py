# Mirror (3x-1 on positive m) of the Mersenne one-gate family.
# Positive world: row (1471,1728), sources 2^j-1 (j=1 mod 18), parent c_j=(2^(j+5)-34)/3, output 81*2^(j-7)-1.
# Mirror: sources 2^j+1 (j=10 mod 18), parent c'_j=(2^(j+5)+34)/3 (=134 mod 144), gate P(c') <-> P(9c'+1), output 81*2^(j-7)+1.
import sys
CYC={1:1,2:1,5:5,7:5,10:5}
for x in [17,25,37,55,82,41,61,91,136,68,34]: CYC[x]=17
def basin(m):
    x=m
    while x>136 or x not in CYC:
        if x&1: x=(3*x-1)>>1
        else: x>>= ((x&-x).bit_length()-1)
        if x<=136 and x not in CYC and x in (3,4,8,11,16,22,44,88,59,118,79,158): pass
    return CYC[x]
J=int(sys.argv[1])
# sanity: closed forms against the word, on negatives
def T(x): return x//2 if x%2==0 else (3*x-1)//2
fails=[];seq=[]
for j in range(10,J,18):
    m=2**j+1; c=(2**(j+5)+34)//3; assert (2**(j+5)+34)%3==0 and c%144==134
    out=81*2**(j-7)+1
    bm,bc,bg,bo=basin(m),basin(c),basin(9*c+1),basin(out)
    assert bm==bc and bg==bo, j           # T-parts of the word preserve basins
    assert bm==basin(3**j+1) and bo==basin(3**(j-3)+1)
    seq.append((j,bc,bg))
    if bc!=bg: fails.append(j)
print('mirror family j=10 mod 18, j<%d: %d members, gate fails at %d'%(J,len(seq),len(fails)))
print('(j, basin(c\'_j), basin(9c\'_j+1)):',seq[:40])
print('failing j:',fails[:60])
b=[basin(3**m+1) for m in range(1,min(J,400))]
print('basin(3^m+1), m=1..:',''.join({1:'a',5:'b',17:'c'}[x] for x in b))
