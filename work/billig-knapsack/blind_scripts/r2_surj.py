# Round 2 (L2): for M coprime to 6, N(w) mod M over words with exactly k odd steps and positive gaps
# equals { 3^(k-1) + sum_{j=1}^{k-1} 3^(k-1-j) h_j : h_j in <2> }.  Find the least k with all residues attained.
import math
def ordm(a,M):
    x=a%M;n=1
    while x!=1: x=x*a%M;n+=1
    return n
for M in (5,7,11,13,17,23,25,31,35,49,55,73,85,91,127,341):
    H=set(pow(2,e,M) for e in range(ordm(2,M)))
    S={1%M}           # k=1: N=1
    k=1
    while len(S)<M and k<5000:
        S={(3*n+h)%M for n in S for h in H}   # N' = 3N + alpha, alpha any element of <2>
        k+=1
    print("M=%d |<2>|=%d ord(3)=%d: all residues attained from k=%d (lemma bound M*ord(3)+1=%d)%s"%(M,len(H),ordm(3,M),k,M*ordm(3,M)+1,"" if len(S)==M else " NOT ATTAINED"))
# cross-check the reduction against actual words (positive gaps, exact integers) for M=7, k=4
import itertools
def N(w): return 0 if not w else 3**(len(w)-1)+2**w[0]*N(w[1:])
for M,k in ((7,4),(31,5)):
    got={N(w)%M for w in itertools.product(range(1,ordm(2,M)+1),repeat=k)}
    S={1}
    for _ in range(k-1): S={(3*n+h)%M for n in S for h in set(pow(2,e,M) for e in range(ordm(2,M)))}
    print("M=%d k=%d: residues from actual words == reduction:"%(M,k), got==S, len(got))
