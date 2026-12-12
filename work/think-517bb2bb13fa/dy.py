# dyadic class-set utilities: a set of residues classes (r, 2^k) kept as a binary trie -> exact counts
import json
class Trie:
    __slots__=('full','ch')
    def __init__(s): s.full=False; s.ch=[None,None]
def add(t,r,k):
    # add class j = r mod 2^k (low bits first)
    for i in range(k):
        if t.full: return
        b=(r>>i)&1
        if t.ch[b] is None: t.ch[b]=Trie()
        t=t.ch[b]
    t.full=True; t.ch=[None,None]
def norm(t):
    if t is None: return False
    if t.full: return True
    a=norm(t.ch[0]); b=norm(t.ch[1])
    if a and b: t.full=True; t.ch=[None,None]; return True
    return False
def count(t,depth,K):
    # number of residues mod 2^K
    if t is None: return 0
    if t.full: return 1<<(K-depth)
    return count(t.ch[0],depth+1,K)+count(t.ch[1],depth+1,K)
def classes(t,r=0,k=0,out=None):
    if out is None: out=[]
    if t is None: return out
    if t.full: out.append((r,k)); return out
    classes(t.ch[0],r,k+1,out); classes(t.ch[1],r|(1<<k),k+1,out); return out
def has(t,j):
    i=0
    while t is not None:
        if t.full: return True
        t=t.ch[(j>>i)&1]; i+=1
    return False
