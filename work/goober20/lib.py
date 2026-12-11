class CSet:
    """union of residue classes; idx[m]=set of residues"""
    def __init__(s): s.idx={}; s.n=0
    def has(s,c,m):
        for mm,d in s.idx.items():
            if m%mm==0 and c%mm in d: return True
        return False
    def has1(s,x):
        for mm,d in s.idx.items():
            if x%mm in d: return True
        return False
    def count(s,x):
        return sum(1 for mm,d in s.idx.items() if x%mm in d)
    def add(s,c,m):
        if s.has(c,m): return False
        s.idx.setdefault(m,set()).add(c%m); s.n+=1; return True
    def items(s): return [(c,m) for m,d in s.idx.items() for c in d]
    def prune(s):
        t=CSet()
        for c,m in sorted(s.items(),key=lambda x:(x[1],x[0])): t.add(c,m)
        return t
    def inter(s,c,m):
        if s.has(c,m): return [(c,m)]
        out=[]
        for mm,d in s.idx.items():
            g=gcd(m,mm)
            for r in d:
                if (r-c)%g==0:
                    l=m//g*mm; k=((r-c)//g*pow(m//g,-1,mm//g))%(mm//g) if mm//g>1 else 0
                    out.append(((c+m*k)%l,l))
        return out
def restrict(c,m,r,M):
    g=gcd(m,M)
    if (r-c)%g: return []
    mm=M//g; t0=((r-c)//g*pow(m//g,-1,mm))%mm if mm>1 else 0
    return [((c+m*t0)%(m*mm),m*mm)]
def image(cls,f,g):
    fc,fs=f; gc,gs=g; out=[]
    for a,m in cls:
        d=gcd(fs,m)
        if (a-fc)%d: continue
        mm=m//d
        t0=((a-fc)//d*pow(fs//d,-1,mm))%mm if mm>1 else 0
        out.append(((gc+gs*t0)%(gs*mm),gs*mm))
    return out
