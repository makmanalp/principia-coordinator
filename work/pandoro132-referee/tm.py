# Pandoro132: transfer-matrix word and difference-word growth for r lift levels along the
# Sturmian clock b_i = ceil((i+1)a)-ceil(i a), a=log2 3. Constraint from (1): f_{i+1}=2^{e-b_i} f_i, e>=1,
# so f_{i+1} >= f_i * 2^{1-b_i}. Counts: words W(l); distinct difference words Dd(l) (subset DP).
import math,sys
a=math.log2(3)
def bseq(n,off=0):
    return [math.ceil((i+1+off)*a)-math.ceil((i+off)*a) for i in range(n)]
def ok(f,g,b): return g*2**(b-1) >= f   # g >= f*2^(1-b)
def run(r,l,off=0):
    L=[2**j for j in range(r)]
    bs=bseq(l,off)
    # words
    cnt={f:1 for f in L}
    for b in bs:
        new={g:0 for g in L}
        for f,c in cnt.items():
            for g in L:
                if ok(f,g,b): new[g]+=c
        cnt=new
    W=sum(cnt.values())
    # difference words: state = frozenset of (f,f') pairs consistent; count distinct d-words
    P=[(f,g) for f in L for g in L]
    start={}
    for (f,g) in P:
        start.setdefault(f-g,set()).add((f,g))
    dp={frozenset(s):1 for s in start.values()}
    for b in bs:
        new={}
        for S,c in dp.items():
            byd={}
            for (f,g) in S:
                for f2 in L:
                    if not ok(f,f2,b): continue
                    for g2 in L:
                        if not ok(g,g2,b): continue
                        byd.setdefault(f2-g2,set()).add((f2,g2))
            for d,T in byd.items():
                k=frozenset(T); new[k]=new.get(k,0)+c
        dp=new
    Dd=sum(dp.values())
    return W,Dd
for r in [2,3,4]:
    for l in [30,60,90]:
        W1,D1=run(r,l); W2,D2=run(r,2*l)
        Cr=(math.log2(W2)-math.log2(W1))/l; Dr=(math.log2(D2)-math.log2(D1))/l
        mu=a*(Cr+Dr)/(Cr*Dr)
        print(f"r={r} l={l}->{2*l}: C~{Cr:.4f} D~{Dr:.4f} CD/(C+D)={Cr*Dr/(Cr+Dr):.4f} mu needed <{mu:.4f}")
    sys.stdout.flush()
