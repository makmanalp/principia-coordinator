# Collect classes mod 2187 reported FULL, re-verify each (mirror of valid, concrete replay, exact partition), emit data.
import sys, random, json
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-6e216d6dc7b2')
from mirror import valid, concrete, sites_of, parse
from mirrorg import fac, lean
def build(seed,period,wB,w9):
    t,m=fac(period); a=7+m; r=946+1152*seed
    gB=sites_of((a,2+t,r),parse(wB)); g9=sites_of((a,4+t,9*r-1),parse(w9))
    return (seed,period,a,gB+[(fm,j,not bw) for (fm,j,bw) in reversed(g9)])
def main(files,outprefix):
    cur=[]; curo=[]; full={}; partial={}
    for f in files:
        for l in open(f):
            p=l.split('|'); h=p[0].split()
            if not h: continue
            if h[0]=='CLOSED': cur.append((int(h[1]),int(h[2]),p[1],p[2]))
            elif h[0]=='OPEN': curo.append((int(h[1]),int(h[2])))
            elif h[0]=='CLASS':
                r=int(h[1])
                assert all(s%2187==r for s,_,_,_ in cur) and all(s%2187==r for s,_ in curo)
                (full if h[2]=='FULL' else partial)[r]=(cur,curo); cur=[]; curo=[]
    book=[]; 
    for r,(cl,_) in sorted(full.items()):
        leaves=[build(*x) for x in cl]
        for lf in leaves:
            assert valid(lf),lf[:2]
            concrete(lf,list(range(20))+[random.getrandbits(b) for b in (30,100,400) for _ in range(2)])
        cells=sorted((l[0],l[1]) for l in leaves)
        assert sum(Fraction(2187,p) for _,p in cells)==1
        for i,(s,p) in enumerate(cells):
            for s2,p2 in cells[:i]:
                m=min(p,p2); assert s%m!=s2%m
        book+=leaves
    mxr=max(Fraction(81000*g[0][0],16384000*(946+1152*l[0])) for l in book for g in l[3])
    print(f"FULL classes {len(full)}; leaves {len(book)}; gates {sum(len(l[3]) for l in book)}; max gates/leaf {max(len(l[3]) for l in book)}; max period {max(l[1] for l in book)} ; max price ratio {float(mxr):.4f}")
    print("partial classes",len(partial),"; their closed share of class (avg):",
          float(sum(sum(Fraction(2187,p) for _,p,_,_ in cl) for cl,_ in partial.values())/max(1,len(partial))))
    print("FULL:",' '.join(map(str,sorted(full))))
    print("PARTIAL:",' '.join(map(str,sorted(partial))))
    open(outprefix+'.lean','w').write("def book : List Leaf := [\n"+lean(book)+"\n]\n")
    json.dump({'full':sorted(full),'partial':{r:[len(c),[list(o) for o in oo]] for r,(c,oo) in partial.items()}},open(outprefix+'.json','w'))
if __name__=="__main__": main(sys.argv[2:],sys.argv[1])
