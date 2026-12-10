from fractions import Fraction as F
from math import gcd
rules=[('even','h','n % 2 = 0',[]),
('a','ohh','n % 4 = 1',[]),
('b','dr','n % 2 = 1','n % 3 = 2'),
('c','Tohhr','n % 8 = 7','n % 3 ≠ 0'),
('d','t','n % 2 = 1','n % 3 = 0','n % 9 ≠ 0'),
('e','ohoddrtohohoddrtdrtohhh','n % 4 = 3','n % 9 = 0'),
('f','ohohhh','n % 16 = 3'),
('g1','ddrdr','n % 16 = 11','n % 9 = 4'),
('g2','ohohhoddrdrdrt','n % 16 = 11','n % 9 = 1 ∨ n % 9 = 7')]
def ex(a,b):  # a,b Fractions: value a*n+b
    c=1
    for q in (a,b): c=c*q.denominator//gcd(c,q.denominator)
    A=int(a*c);B=int(b*c)
    s=f"{A} * n" if A!=1 else "n"
    if B>0: s+=f" + {B}"
    if B<0: s+=f" - {-B}"
    return f"({s}) / {c}" if c!=1 else f"({s})"
out=[]
for r in rules:
    name,w=r[0],r[1]; hyps=[x for x in r[2:] if x]
    a,b=F(1),F(0); vals=[(a,b)]; steps=[]
    for L in w:
        if L=='o': a,b=3*a,3*b+1; steps.append('hO _ _ (by omega) (by omega)')
        if L=='h': a,b=a/2,b/2; steps.append('hE _ _ (by omega)')
        if L=='d': a,b=2*a,2*b; steps.append('(hE _ _ (by omega)).symm')
        if L=='r': a,b=(a)/3,(b-1)/3; steps.append('(hO _ _ (by omega) (by omega)).symm')
        if L=='t': a,b=a/3,b/3; steps.append('hT _ _ (by omega) (by omega) (by omega)')
        if L=='T': a,b=3*a,3*b; steps.append('(hT _ _ (by omega) (by omega) (by omega)).symm')
        vals.append((a,b))
    hs=" ".join(f"(h{i} : {h})" for i,h in enumerate(hyps))
    s=f"theorem rule_{name} (n : ℕ) {hs} :\n    P n ↔ P ({ex(*vals[-1])}) := by\n  calc P n"
    for st,v in zip(steps,vals[1:]):
        s+=f"\n      _ ↔ P ({ex(*v)}) := {st}"
    out.append(s)
print("\n\n".join(out))
