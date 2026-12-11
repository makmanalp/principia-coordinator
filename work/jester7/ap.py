import re,os,json,sys
from fractions import Fraction as Fr
from math import gcd
A='<scratch>/d10/all/'
Lj=json.load(open('<scratch>/d10s/lists.json'))
def lists(ns,typ=None):
    return {k.split('|')[1]:f for k,(fn,t,f) in Lj.items() if k.split('|')[0]==ns and (typ is None or t==typ)}
FOOT=lists('Row314FootRank','Gate')
CAT=[]
for line in open(A+'Row314CarrySixCatalog.lean',encoding='utf8'):
    m=re.match(r'\s*\| (\S+) : Book ⟨(\d+),(\d+)⟩ Row314FootRank\.(\S+)',line)
    if m: CAT.append((int(m.group(2)),int(m.group(3)),m.group(4)))
def rays(fn,name):
    out=[]
    for line in open(A+fn,encoding='utf8'):
        m=re.search(r'\| ray\d+ .*'+name+r' \((\d+)\+(\d+)\*t\)',line)
        if m: out.append((int(m.group(1)),int(m.group(2))))
    return out
SIXIM=rays('Row314TwoFamilyLower.lean','SixImages'); DIR=rays('Row314RepriceLower.lean','DirectImages')
def solve(C0,S0,C,S):
    """t with C0+S0*t = C mod S -> (r,m) or None"""
    g=gcd(S0,S)
    if (C-C0)%g: return None
    m=S//g
    if m==1: return (0,1)
    r=((C-C0)//g)*pow(S0//g,-1,m)%m
    return (r,m)
def meet(c1,c2):
    (r1,m1),(r2,m2)=c1,c2
    g=gcd(m1,m2)
    if (r1-r2)%g: return None
    l=m1//g*m2
    # crt
    k=((r2-r1)//g)*pow(m1//g,-1,m2//g)%(m2//g) if m2//g>1 else 0
    return ((r1+m1*k)%l,l)
def sub(c1,c2):
    """c1 subset of c2"""
    return c1[1]%c2[1]==0 and (c1[0]-c2[0])%c2[1]==0
def reduce(X):
    X=sorted(set(X),key=lambda c:c[1]); keep=[]
    for c in X:
        if not any(sub(c,k) for k in keep): keep.append(c)
    return keep
def measure(X):
    """exact density of union of classes (inclusion-exclusion via recursion)"""
    X=reduce(X)
    tot=Fr(0)
    # union measure = sum over i of mu(X_i minus earlier)
    for i,c in enumerate(X):
        inter=[meet(c,d) for d in X[:i]]
        inter=[x for x in inter if x]
        tot+=Fr(1,c[1])-(measure(inter) if inter else 0)
    return tot
