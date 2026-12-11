import pickle
from fractions import Fraction
gates=pickle.load(open('gates.pkl','rb'))
def v(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
G=[(c,v(s,2),v(s,3)) for c,s in gates]
def hits(Bs):
    return [(c,a,b) for c,a,b in G if (Bs-c)%(2**a)==0]
cents=[-4,-6,-8,-10,-12,-20,-22,-24,-28,-32,-34,-36,-38,-44,-2,-14,-16,-18,-26,-30,-40,-42,0,2,4]
for hs in cents:
    Bs=82+288*hs
    H=hits(Bs)
    # density in 3-adic: union of classes c mod 3^b
    M=max([b for _,_,b in H],default=0)
    # exact measure of union via residues mod 3^M restricted to B = 1 mod 9 (B%9==1 always) -> count classes mod 3^M with r%9==1
    if H:
        # avoid enumerating 3^22: use set of (c mod 3^b, b), dedupe by containment
        cl=sorted({(c%3**b,b) for c,a,b in H},key=lambda x:x[1])
        keep=[]
        for r,b in cl:
            if not any(r%3**b2==r2 for r2,b2 in keep): keep.append((r,b))
        dens=sum(Fraction(1,3**(b-2)) for r,b in keep)  # relative to B=1 mod 9
    else: dens=0;keep=[]
    print(hs,Bs,'gates matching 2-adically:',len(H),'3-adic classes',len(keep),'share of shell in Foot', float(dens), 'max a',max([a for _,a,_ in H],default=None), [(r,b) for r,b in keep][:4])
