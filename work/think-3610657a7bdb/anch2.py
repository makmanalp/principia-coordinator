# anchor search at h*=-2/3 (B0=-110, A0=-991): straight and crossed helper anchors c0=82+288*m/3^e
import sys, math, json
CYC=[-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]
memo={-17:(0,0)}
def NO(p,d,cap=600):
    """steps, odd steps for p/3^d to reach -17 (None if not)."""
    path=[]; n=o=0
    while True:
        if d==0 and p in memo:
            r=memo[p]
            if r is None: res=None
            else: res=(n+r[0],o+r[1])
            break
        if n>cap or (d==0 and p in (-1,-5,-7,-10,0,1,2)) or (d==0 and p>0):
            res=None; break
        if d==0: path.append((p,n,o))
        if p%2==0: p//=2
        else:
            o+=1
            if d>0: p=(p+3**(d-1))//2; d-=1
            else: p=(3*p+1)//2
        n+=1
    for (q,nn,oo) in path:
        memo[q]=None if res is None else (res[0]-nn,res[1]-oo)
    return res
NB,OB=NO(-110,0); NA,OA=NO(-991,0)
print('B0',NB,OB,'A0',NA,OA,file=sys.stderr)
def red(n,s):  # reduce mod lap (11,7): return (n mod 11, s - 7*(n//11))
    q=n//11; return (n-11*q, s-7*q)
out=[]
MS=[int(x) for f in sys.argv[1:] for x in open(f)]
for e in [0]:
    for m in MS:
        if e>0 and m%3==0: continue
        # c0 = 82+288m/3^e ; as p/3^d
        if e<=2: p=82+(288//3**e)*m; d=0
        else: p=82*3**(e-2)+32*m; d=e-2
        r1=NO(p,d)
        if r1 is None: continue
        # 9c0-1
        if e<=2: p2=9*p-1; d2=0
        elif e==3: p2=9*82*3+ 9*32*m; p2=(p2)//3-1; d2=0   # 9c0-1 = (9*(246+32m))/3 -1
        else: p2=9*(82*3**(e-2)+32*m)-3**(e-2); d2=e-2; 
        if e>=4:
            # reduce: 9c0-1 = 9p/3^(e-2) -1 = (p*9 - 3^(e-2))/3^(e-2) = (p - 3^(e-4))/3^(e-4)
            p2=p-3**(e-4); d2=e-4
        r2=NO(p2,d2)
        if r2 is None: continue
        Nc,Oc=r1; Nd,Od=r2
        tcl = 'own1' if (e==0 and m%2==0) or (e>0 and m%2==0) else ('c5' if m%8==7 else None)
        if tcl is None: continue
        for typ in ('S','X'):
            if typ=='S':
                v1=(Nc-NB, Oc-OB); v2=(Nd-NA, Od-OA); shift=0   # dc = 2^n 3^-s dB
            else:
                v1=(Nc-NA, Oc-OA-2); v2=(Nd-NB, Od-OB+2)          # dc = 2^n1 3^(2-s1) dB ; 9dc=2^n2 3^-s2 dB -> dc=2^n2 3^(-s2-2)
            if red(*v1)!=red(*v2): continue
            lapdiff=(v2[0]-v1[0])//11   # arm2 laps relative to arm1
            n0,s0=v1
            # choose lap l: (n,S)=(n0+11l,s0+7l); integrality: e==0 -> S<=-1 ; e>=1 -> S+1==e
            ls=[]
            if e==0:
                l=math.floor((-1-s0)/7)
                ls=[l-q for q in range(0,12)]
            else:
                if (e-1-s0)%7==0: ls=[(e-1-s0)//7]
            for l in ls:
                n=n0+11*l; Sx=s0+7*l
                lr=n-Sx*math.log2(3)
                if tcl=='own1' and lr>=0: continue
                if tcl=='c5' and lr>=30: continue
                # clocks: arm1: caller-side anchor X1 (B0 for S, A0 for X) with N1; helper side Nc. i1 = NX1+11a, j1 = Nc+11b, j1-i1 = n(+0)
                NX1,NX2 = (NB,NA) if typ=='S' else (NA,NB)
                # arm1: j-i = n  => Nc+11b - NX1 - 11a = n
                k1=(n-(Nc-NX1))//11  # b-a
                a1=max(0,-k1); i1=NX1+11*a1; j1=i1+n
                k2=(n-(Nd-NX2))//11
                a2=max(0,-k2); i2=NX2+11*a2; j2=i2+n
                iB,iA=(i1,i2) if typ=='S' else (i2,i1)
                K=max(iB,iA)-5
                out.append((K,typ,tcl,e,m,n,Sx,round(lr,2),i1,j1,i2,j2))
out.sort()
json.dump(out,open('anch2.json','w'))
print(len(out))
for typ in 'SX':
    for tcl in ('own1','c5'):
        sel=[x for x in out if x[1]==typ and x[2]==tcl]
        print(typ,tcl,len(sel)); [print('  ',x) for x in sel[:12]]
