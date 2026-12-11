# Goober13: reconstruct and replay meet words for closed own-1 cylinders (engine-exact, ExactGateMeetWord314 semantics)
import sys, random
sys.setrecursionlimit(100000)
src=open('<repo>/work/lean-93244fb8eccc/words.py').read().split('tariff=')[0]
exec(src)   # siteK, siteOK, step, exe, T, lean  (Pandoro16's emulation of the landed engine)
MAXG=4; DB=[16,8,4,0,0]
def search(k,r):
    B=82+576*r; i0=6+k; cA=243000*9*2**i0; cE=243000*B
    sides=[]
    for f0 in [(i0,2,B),(i0,4,9*B-1)]:
        seen={}   # form -> (g, word tuple)
        def explore(f,g,last,word):
            while True:
                if f in seen and seen[f][0]<=g: return
                seen[f]=(g,word)
                i,c,e=f
                if g<MAXG and c>=2:
                    if last!=2 and e%9==1 and siteOK(cA,cE,f): explore((i,c+2,9*e-1),g+1,1,word+('U',))
                    s=(i,c-2,(e+1)//9)
                    if last!=1 and e%81==8 and siteOK(cA,cE,s): explore(s,g+1,2,word+('N',))
                if g<MAXG: back(f,g,DB[g],word)
                last=0
                if i<1: return
                f=step(f); word=word+('F',)
        def back(f,g,d,word):
            i,c,e=f
            if d<=0 or i>=38: return
            for mv,f2 in (('E',(i+1,c,2*e)),('O',(i+1,c-1,(2*e-1)//3) if (c>=1 and e%3==2) else None)):
                if f2 is None: continue
                i2,c2,e2=f2; w2=word+(mv,)
                if c2>=2:
                    if e2%9==1 and siteOK(cA,cE,f2): explore((i2,c2+2,9*e2-1),g+1,1,w2+('U',))
                    s=(i2,c2-2,(e2+1)//9)
                    if e2%81==8 and siteOK(cA,cE,s): explore(s,g+1,2,w2+('N',))
                back(f2,g,d-1,w2)
        explore(f0,0,0,())
        sides.append(seen)
    best=None
    for f in sides[0]:
        if f in sides[1]:
            g=sides[0][f][0]+sides[1][f][0]
            if best is None or g<best[0]: best=(g,f,sides[0][f][1],sides[1][f][1])
    return best
def pack(w):
    out=[]; n=0
    for m in w:
        if m=='F': n+=1
        else:
            if n: out.append(('F',n)); n=0
            out.append(m)
    if n: out.append(('F',n))
    return out
def KK(y):
    r=y%3456
    return k303(r) if r%144==91 else (k224(r) if r%288==244 else (243000 if (r%288==82 and (r//288)%2==0) else None))
def replay(k,r,w0,w9,g):
    B=82+576*r; i0=6+k; cA=243000*9*2**i0; cE=243000*B
    assert exe(cA,cE,w0,(i0,2,B))==g and exe(cA,cE,w9,(i0,4,9*B-1))==g
    # numeric replay on cofactors: every move relates true values
    for z in [0,1,2,3,7]+[random.getrandbits(b) for b in (20,64,200,300)]:
        for f,w in (((i0,2,B),w0),((i0,4,9*B-1),w9)):
            x=2**f[0]*3**f[1]*z+f[2]
            if f[1]==2: assert x==82+576*(r+2**k*z)
            for m in w:
                if m[0]=='F':
                    for _ in range(m[1]): x=T(x)
                elif m=='E': x=2*x
                elif m=='O': y=(2*x-1)//3; assert T(y)==x and y%2==1; x=y
                elif m=='U': assert x%9==1 and KK(x)*x<243000*(82+576*(r+2**k*z)); x=9*x-1
                elif m=='N': y=(x+1)//9; assert 9*y-1==x and y%9==1 and KK(y)*y<243000*(82+576*(r+2**k*z)); x=y
            assert x==2**g[0]*3**g[1]*z+g[2]
    return True
if __name__=='__main__':
    n=0
    for line in open(sys.argv[1]):
        _,k,r,g=line.split(); k=int(k); r=int(r)
        if k>int(sys.argv[2]): continue
        b=search(k,r)
        if b is None: print("MISS",k,r); continue
        w0,w9=pack(b[2]),pack(b[3]); replay(k,r,w0,w9,b[1]); n+=1
        print("OK",k,r,b[0],b[1],"|",lean(w0),"|",lean(w9))
    print("replayed",n,file=sys.stderr)
