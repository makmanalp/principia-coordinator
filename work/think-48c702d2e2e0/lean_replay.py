"""Exact Python mirror of CrestClassSuffices.validTree (Lean semantics, natural-number division)."""
import sys
sys.setrecursionlimit(100000)
def aligns(L,x,s,R,y): return L*x[0]==R*y[0] and L*x[1]+s==R*y[1]
def residue(p,m,r): return p[0]%m==0 and p[1]%m==r
def in_class(M,rs,p): return p[0]%M==0 and (p[1]%M) in rs
def nsub(a,b): return a-b if a>=b else 0
def nxt(m,x):
    a,b=x
    if m=='A': return (a//2,(b+1)//2)
    if m=='a': return (2*a,nsub(2*b,1))
    if m=='B': return (3*a//2,3*b//2)
    if m=='b': return (2*a//3,2*b//3)
    if m=='J': return (3*a,3*b)
    if m in 'kj': return (a//3,b//3)
    raise ValueError(m)
def permitted(M,rs,m,x,y):
    if m=='A': return aligns(1,x,1,2,y)
    if m=='a': return aligns(1,y,1,2,x)
    if m=='B': return x[1]>0 and aligns(3,x,0,2,y)
    if m=='b': return y[1]>0 and aligns(3,y,0,2,x)
    if m=='J': return residue(x,4,3) and aligns(3,x,0,1,y)
    if m=='k': return residue(y,4,3) and aligns(3,y,0,1,x)
    if m=='j': return y[1]>=5 and residue(y,4,1) and in_class(M,rs,y) and aligns(3,y,0,1,x)
def replay(M,rs,x,word):
    for ch in word:
        y=nxt(ch,x)
        if not permitted(M,rs,ch,x,y): return None
        x=y
    return x
def valid_leaf(M,rs,x,word):
    y=replay(M,rs,x,word)
    return y is not None and 2<=y[1] and y[0]<=x[0] and y[1]<x[1]
# tree: ('L',word) | ('2',s,t) | ('3',r,s,t)
def valid_tree(M,rs,tr,a,b):
    if tr[0]=='L': return valid_leaf(M,rs,(a,b),tr[1])
    if tr[0]=='2': return valid_tree(M,rs,tr[1],2*a,b) and valid_tree(M,rs,tr[2],2*a,b+a)
    return all(valid_tree(M,rs,tr[1+i],3*a,b+i*a) for i in range(3))
def leaves(tr): return 1 if tr[0]=='L' else sum(leaves(c) for c in tr[1:])
def maxword(tr): return len(tr[1]) if tr[0]=='L' else max(maxword(c) for c in tr[1:])
def to_lean(tr):
    if tr[0]=='L': return '(.leaf "%s")'%tr[1]
    if tr[0]=='2': return '(.two %s %s)'%(to_lean(tr[1]),to_lean(tr[2]))
    return '(.three %s %s %s)'%tuple(to_lean(c) for c in tr[1:])
if __name__=='__main__':
    # sanity: landed certNotThree
    L=lambda w:('L',w)
    t=('2',L("A"),('2',('3',('3',('3',L("BaJaaaabbbajAABABBkjA"),L("BaJaababaabajAAABABBkjA"),L("BaJaaaabbbajAABjAA")),L("aJbajAA"),L("aJbajAA")),('3',L("aj"),L("aj"),L("abb")),L("b")),L("BA")))
    print(valid_tree(3,[1,2],t,1,3), leaves(t))
