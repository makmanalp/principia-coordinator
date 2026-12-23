"""Independent checks of draft A (binary return words) finite claims. Written from the statements."""
from functools import lru_cache
from itertools import product

def rotations(w): return {w[i:]+w[:i] for i in range(len(w))}
def canon(w): return min(rotations(w))
def primitive(w):
    n=len(w); return all(not (n%p==0 and w==w[:p]*(n//p)) for p in range(1,n))

def gaps(word, A):
    # word: tuple of symbols over two letters; circular; counts of non-A between successive A's
    n=len(word); idx=[i for i,c in enumerate(word) if c==A]
    res=[]
    for j,i in enumerate(idx):
        nxt=idx[(j+1)%len(idx)]
        d=(nxt-i-1)%n if len(idx)>1 else n-1
        res.append(d)
    return res,idx

@lru_cache(maxsize=None)
def red(word):
    # word: canonical tuple over letters 0/1 (abstract); True if some choice sequence reaches singleton
    letters=set(word)
    if len(letters)<2: return False
    for L in letters:
        if word.count(L)==1: return True
    for A in letters:
        B=[l for l in letters if l!=A][0]
        g,idx=gaps(word,A)
        vals=sorted(set(g))
        if len(vals)!=2: continue
        a,b=vals
        new=tuple(0 if x==a else 1 for x in g)
        if red(canon_t(new)): return True
    return False

def canon_t(t): return min(t[i:]+t[:i] for i in range(len(t)))

def isred(w): return red(canon_t(tuple(int(c) for c in w)))

def affine(U):
    # returns (k, c, s): after U, x -> (3^k x + c)/2^s
    k=0;c=0;s=0
    for b in U:
        if b=='1': c=3*c+2**s; k+=1
        s+=1
    return k,c,s
# check affine: x -> (3x+1)/2 : composition. Verify numerically
from fractions import Fraction as Fr
def run(U,x):
    for b in U: x = (3*x+1)/Fr(2) if b=='1' else x/Fr(2)
    return x
for U in ['1','0','101','1100','0011011']:
    k,c,s=affine(U); x=Fr(7,3)
    assert run(U,x)==Fr(3**k*x+c, 1)/2**s, U

def M(U): k,c,s=affine(U); return 2**s-3**k
def Delta(X,Y):
    kx,cx,sx=affine(X); ky,cy,sy=affine(Y)
    return cx*M(Y)-cy*M(X)
def strip23(n):
    n=abs(n)
    if n==0: return 0
    while n%2==0: n//=2
    while n%3==0: n//=3
    return n
def roots(P):
    return [P[:d] for d in range(1,len(P)+1) if len(P)%d==0 and P==P[:d]*(len(P)//d)]

def uni_choices(w):
    out=[]
    for r in sorted(rotations(w)):
        for cut in range(1,len(r)):
            P,Q=r[:cut],r[cut:]
            for X in roots(P):
                for Y in roots(Q):
                    out.append((r,X,Y,Delta(X,Y)))
    return out

w='0011011'
ch=uni_choices(w)
print('0011011 in Red:',isred(w),' choices:',len(ch),' distinct rotations:',len(rotations(w)))
print(' stripped |Delta| set:',sorted({strip23(d) for *_,d in ch}))
w2='0010111'
print('0010111 in Red:',isred(w2))
X,Y='101','1100'
print(' (101)(1100) is rotation:', X+Y in rotations(w2),' M:',M(X),M(Y),' Delta:',Delta(X,Y))
for A in '01':
    g,_=gaps(tuple(int(c) for c in w2),int(A)); print('  gaps after',A,sorted(set(g)))
print(' (S,K):',len(w),w.count('1'),len(w2),w2.count('1'))
# also any rotation/factorization of 0010111 in Uni
print(' 0010111 uni stripped set:',sorted({strip23(d) for *_,d in uni_choices(w2)}))

# tree words
def tree_words(S):
    res=set(); stack=[('0','1'),('1','0')]
    seen=set()
    while stack:
        u,v=stack.pop()
        if (u,v) in seen or len(u)+len(v)>S: continue
        seen.add((u,v))
        for a in range(1,S+1):
            for b in range(1,S+1):
                L=a*len(u)+b*len(v)
                if L==S:
                    ww=u*a+v*b
                    if primitive(ww): res.add(canon(ww))
        stack.append((u,u+v)); stack.append((u+v,v))
    return res

# f substitution
def sub(w,m): return ''.join(m[c] for c in w)
f={'0':'01','1':'01011'}
for n in range(2,5):
    wn='0'+'011'*n
    fw=sub(wn,f)
    S,K=len(fw),fw.count('1')
    T=tree_words(S)
    print(f'n={n}: wn Red {isred(wn)} tree {canon(wn) in tree_words(len(wn))}; f(wn) S={S} K={K} (12n+2={12*n+2},7n+1={7*n+1}) Red {isred(fw)} tree {canon(fw) in T} prim {primitive(fw)} range {3**K<2**S<4**K}')
# f as composition of G,H
G={'0':'0','1':'01'}; H={'0':'01','1':'1'}
def comp(seq):
    m={'0':'0','1':'1'}
    for g in seq: m={c:sub(m[c],g) for c in '01'}  # apply g after m (m then g)
    return m
found=[]
for L in range(1,6):
    for seq in product([('G',G),('H',H)],repeat=L):
        m=comp([s[1] for s in seq])
        if m==f: found.append(''.join(s[0] for s in seq))
        m2={'0':'0','1':'1'}
        for g in [s[1] for s in seq]: m2={c:sub(g[c],m2) for c in '01'} if False else {c:''.join(m2[x] for x in g[c]) for c in '01'}
        if m2==f: found.append('rev:'+''.join(s[0] for s in seq))
print('f compositions:',found[:4])
# tree subset of Red check S<=14, and Red\Tree count small S
for S in (7,10):
    T=tree_words(S)
    allw={canon(''.join(p)) for p in product('01',repeat=S)}
    R={w for w in allw if primitive(w) and isred(w)}
    print(S,'|T|',len(T),'|R|',len(R),'T subset R',T<=R)
