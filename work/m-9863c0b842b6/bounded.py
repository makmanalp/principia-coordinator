"""Bounded-w tower cells: 243k+17 = 2^h w, w odd, w < 243*NW (one residue class mod 243 => NW/... members).
For each member: run B and 9B-1 synchronously; report genuine synchronous merger (x==y with odd-count offset 2,
i.e. equal affine forms on the class mod 2^clock) and its clock; else parity of Delta."""
import sys, math
def T(x): return x//2 if x%2==0 else (3*x+1)//2
NW=int(sys.argv[1])
for h in [int(a) for a in sys.argv[2].split(',')]:
    w0=(17*pow(2**h,-1,243))%243
    tot=mer=odd=even0=fake=0; clocks=[]
    for q in range(NW):
        w=w0+243*q
        if w%2==0: continue
        k=(2**h*w-17)//243; B=10+144*k
        x=B;y=9*B-1; ix=iy=0; p=0; sx=sy=None
        merged=None
        while sx is None or sy is None:
            if x==y and merged is None and sx is None and sy is None:
                merged=(p,ix-iy)
            if x==1 and sx is None: sx=p
            if y==1 and sy is None: sy=p
            if x&1: ix+=1; x=(3*x+1)//2
            else: x//=2
            if y&1: iy+=1; y=(3*y+1)//2
            else: y//=2
            p+=1
        tot+=1
        if merged:
            if merged[1]==2: mer+=1; clocks.append(merged[0])
            else: fake+=1
        if (sy-sx)%2: odd+=1
        if sy==sx: even0+=1
    clocks.sort()
    print('h',h,'members',tot,'genuine mergers',mer,'(share %.4f)'%(mer/tot),'Delta=0',even0,'Delta odd',odd,'coincidence with wrong slope',fake,
          'merger clock min/median',(clocks[0],clocks[len(clocks)//2]) if clocks else None,'min clock/h','%.2f'%(clocks[0]/h) if clocks else None,flush=True)
