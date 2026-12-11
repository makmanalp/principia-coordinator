import sys
sys.path.insert(0,'<repo>/work/price-game-dunce4')
import pg
def words(n):
    # n>=0: companion F(10+n) E2 O(3+n) ...
    if n%2==0: return 'FFFFEE', 'F'*(10+n)+'EE'+'O'*(3+n)+'EEEOOEOEO'+'N'+'FFFFFF'
    return 'FFFFEE'+'OOOEOE'+'U', 'F'*(10+n)+'EE'+'O'*(3+n)+'EEEOOEOEO'
for n in range(0,7):
    wB,w9=words(n); per=288*2**n; hits=[]
    for h in range(7,3*per,8):
        try: g=pg.run(82+288*h,wB,w9); hits.append((h,g))
        except AssertionError: pass
    res=sorted(set(h%per for h,_ in hits))
    out=[]
    for r in res:
        hs=[(h,g) for h,g in hits if h%per==r]
        if len(hs)>=2:
            (h0,g0),(h1,g1)=hs[0],hs[1]
            e=g0[0]; be=(g1[0]-g0[0])  # slope per `per` in h
            e0=e-be*(h0//per)
            out.append((r,per,len(hs),e0,be,pg.cname(pg.classify(e0,be)), round(be/(288*per),4)))
    print(n,len(hits),out)
