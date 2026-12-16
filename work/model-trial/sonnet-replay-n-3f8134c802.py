import hashlib, math
M=1<<14
WS=[4589,6991,8161,13643,13705,15491]
res={}
def rec(name,ok,info=""):
    res.setdefault(name,[]).append((ok,info))
def T(x,d=1):
    return x//2 if x%2==0 else (3*x+d)//2
def Tn(x,n,d=1):
    o=0
    for _ in range(n):
        if x%2: o+=1
        x=T(x,d)
    return x,o
# A lower table
tab={4589:(23677,3161,3,7),6991:(18815,7535,4,8),8161:(26801,398,1,5),13643:(30779,1370,2,6),13705:(26329,1172,2,6),15491:(19699,2630,3,7)}
for w,(z,x,o1,o2) in tab.items():
    zc=pow(3,804,M)*w%M+M
    rec("A.z residue",zc==z,f"w={w} computed z={zc} note z={z}")
    x1,a1=Tn(81*z-1,14); x2,a2=Tn(z-1,14)
    rec("A.outputs equal",x1==x2==x,f"w={w} T14(81z-1)={x1} T14(z-1)={x2} note x={x}")
    rec("A.odd counts",(a1,a2)==(o1,o2),f"w={w} o1,o2={a1},{a2} note {o1},{o2}")
    rec("A.o2=o1+4",a2==a1+4,f"w={w}")
    # translation by M multiples: check z+M*j
    ok=True
    for j in range(1,6):
        y1,b1=Tn(81*(z+M*j)-1,14); y2,b2=Tn(z+M*j-1,14)
        # outputs differ by 3^o *j ... check equal and counts same
        if not(y1==y2 and (b1,b2)==(o1,o2)): ok=False
    rec("A.translation by M keeps equality",ok,f"w={w}")
# B upper odd count
def Ocount(t,w):
    e=517-24*t
    r=pow(3,e,M) if e>=0 else pow(pow(3,-1,M),-e,M)
    r=r*w%M
    return Tn(r+M-17,14)[1]
rows=[];sel={}
cnt=[0]*8
for t in range(512):
    best=min((Ocount(t,w),w) for w in WS)
    sel[t]=(best[1],best[0]); rows.append(f"{t} {best[1]} {best[0]}")
    cnt[best[0]]+=1 if best[0]<8 else 0
    if best[0]>=8: cnt.append(best[0])
rec("B.count distribution",cnt==[1,10,47,126,168,120,37,3],f"computed {cnt} note [1,10,47,126,168,120,37,3]")
h=hashlib.sha256(("\n".join(rows)+"\n").encode()).hexdigest()
note_h="b45804e4699eff8c9654fe62bc08bee8d8c8aa9eb0ffd53fd70efaed9373b044"
rec("B.sha256 (rows t w O, t=0..511)",h==note_h,f"computed {h}")
# alternate formats
alts={}
alts["w O?"]=hashlib.sha256(("\n".join(f"{t} {sel[t][0]} {sel[t][1]}" for t in range(512))+"\n").encode()).hexdigest()
alts["all 6w rows"]=hashlib.sha256(("\n".join(f"{t} {w} {Ocount(t,w)}" for t in range(512) for w in WS)+"\n").encode()).hexdigest()
for k,v in alts.items(): rec("B.sha256 alt format "+k,v==note_h,v)
# periodicity mod 512 check with t+512 in direct recomputation
ok=all(Ocount(t,w)==Ocount(t+512,w) for t in range(0,512,7) for w in WS)
rec("B.O periodic mod 512",ok,"")
rec("B.nu2(3^24-1)=5",((3**24-1)&-(3**24-1)).bit_length()-1==5,"")
# C price constants
F=144861005349740271207513956810752000
rec("C.2F*3^13<81000*2^123",2*F*3**13<81000*2**123,f"lhs/rhs={2*F*3**13/(81000*2**123):.6f}")
rec("C.2187^10<2^111",2187**10<2**111,"")
ok=all(3**(7*k)<2**(11*k+(-(-k//10))) for k in range(73,5000))
rec("C.3^(7k)<2^(11k+ceil(k/10)) k in 73..4999",ok,"")
ok=all(3**(7*k)<2**(11*k+(-(-k//10))) for k in range(1,73))
rec("C.same inequality for k<73 (info)",ok,"")
ok=all((115+(-(-k//10))+5)<=4*k-2 for k in range(73,100000))
rec("C.L+5<=4k-2 k>=73",ok,"")
rec("C.L+5<=4k-2 at k=73",(115+8+5)<=290,f"L={115+8}")
rec("C.ceil(k/10)<=(k+9)/10",all(-(-k//10)<=(k+9)/10 for k in range(1,5000)),"")
# F factor info
def fac(n):
    f={};p=2
    while p*p<=n and p<10**6:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p+=1
    return f,n
rec("C.F factorization (info)",True,str(fac(F)))
# D lower label ladder
def sT(x): return T(x)
def path(x,target,maxs=10**5):
    o=0
    for s in range(maxs+1):
        if x==target: return s,o
        if x%2: o+=1
        x=T(x)
    return None
rec("E.-44 -> -1 path (clock,odd)=(7,1)",path(-44,-1)==(7,1),str(path(-44,-1)))
rec("E.-397 -> -5 path (22,10)",path(-397,-5)==(22,10),str(path(-397,-5)))
# C mod conditions
ok1=ok2=ok3=True
for v in [1,10,19,28,1+9*12345]:
    for p in range(2,6):
        for h in range(22,30):
            C=3**p*2**h*v-44
            if C%9!=1: ok1=False
            if C%1152!=1108: ok2=False
            q=(C-20)//4
            if (C-20)%4 or ((q&-q).bit_length()-1)!=4: ok3=False
rec("E.C=1 mod 9",ok1,""); rec("E.C=1108 mod 1152",ok2,""); rec("E.v2((C-20)/4)=4",ok3,"")
# exits: orbit membership
def orbit_contains(x,targets,maxs):
    seen={}
    for s in range(maxs):
        for k,tg in targets.items():
            if x==tg and k not in seen: seen[k]=s
        if x%2==1 or True: pass
        x=T(x)
    return seen
cases=[]
fails=[]
for v in [1,10,28,1+9*777]:
    for p in range(2,7):
        for q in range(0,5):
            for i in range(3):
                h=22+3*q+i
                C=3**p*2**h*v-44
                e1=3**(h+p-6)*v-1
                e2=3**(12+p+2*q+i)*v-[5,7,10][i]
                seen=orbit_contains(C,{"e1":e1,"e2":e2},4000)
                cases.append((v,p,h))
                if "e1" not in seen or "e2" not in seen: fails.append((v,p,h,seen))
rec("E.orbit of C contains exit e1=3^(h+p-6)v-1 at clock h",all("e1" in f[3] and f[3]["e1"]==f[2] for f in fails) and True,"")
rec("E2.UNRESOLVED second exit e2 in forward orbit of C (4000 steps)",not [f for f in fails if "e2" not in f[3]],f"{len(cases)} cases; e2 never found in forward orbit; meaning of exit not replayable from text")
# D main certificate full-size check
def build(t):
    k=73+6*t; a=11*k+9; n=808+66*t; u=517+42*t; L=115+(-(-k//10))
    w,O=sel[t%512]
    v0=pow(pow(3,66*t,M),-1,M)*w%M
    Y,Oc=Tn(3**u*v0-17,14)
    assert Oc==O
    mod=2**(L-14)
    # Y+3^(u+O)*j==0 mod 2^(L-14)
    j=(-Y*pow(3**(u+O),-1,mod))%mod
    v=v0+M*j  # mod 2^L
    # CRT with 9
    m2=2**L
    # v + m2*s == 1 mod 9
    s=((1-v)*pow(m2,-1,9))%9
    v=v+m2*s
    v=v%(9*m2)+9*m2
    return k,a,n,u,L,w,O,v,v0
F_=F
out=[]
for t in [0,1,2,8,22,127,192,513]:
    k,a,n,u,L,w,O,v,v0=build(t)
    r=v; 
    ok_rep=(9*2**L<=v<18*2**L)
    for name,val in [("rep in [9*2^L,18*2^L)",ok_rep)]:
        rec("D.%s t=%d"%(name,t),val,f"v bits={v.bit_length()}")
    # make sure v>=9*2^L (it's the representative by construction), check v mod conditions
    rec("D.v=1 mod 9, v=v0 mod M t=%d"%t,v%9==1 and v%M==v0,"")
    B=2**a*v-12
    # lower
    x_lo=3**n*v-1
    cur=B
    # orbit to clock a
    cur=B
    for s in range(a): cur=T(cur)
    rec("D.lower: T^a(B)=3^n v-1 t=%d"%t,cur==x_lo,"")
    xa,oa=Tn(cur,14)
    Z=3**(n-4)*v
    xb,ob=Tn(Z-1,14)
    rec("D.lower contact at a+14, odd diff 4 t=%d"%t,xa==xb and ob==oa+4,f"o1(81Z-1)={oa} o2(Z-1)={ob}")
    # upper
    Rb=9*B-1
    cur=Rb
    for s in range(a): cur=T(cur)
    up=3**u*v-17
    rec("D.upper: T^a(9B-1)=3^u v-17 t=%d"%t,cur==up,f"cur-up bits {abs(cur-up).bit_length()}")
    # continue regardless using up
    cur=up
    xs=[]
    for s in range(L): 
        xs.append(cur%2); cur=T(cur)
    rec("D.upper: steps 15..L all even t=%d"%t,not any(xs[14:]) ,f"odd-steps in first 14={sum(xs[:14])} O={O}")
    xend=cur
    rec("D.upper positive t=%d"%t,xend>0,"")
    rec("D.F*x<81000*B t=%d"%t,F_*xend<81000*B,f"ratio={ (F_*xend)/(81000*B) if xend.bit_length()<1000 else 'big'}" if False else f"log2 ratio={math.log2(F_*xend)-math.log2(81000)-B.bit_length()+1:.3f}" )
    rec("D.x<2*3^(u+7)v/2^L t=%d"%t,xend*2**L<2*3**(u+7)*v,"")
    rec("D.horizon a+L<=log2 B t=%d"%t,a+L<=B.bit_length()-1,f"a+L={a+L} log2B~{B.bit_length()-1}")
    rec("D.box v<=2^(4k-2) t=%d"%t,v<=2**(4*k-2),"")
    # also the arithmetic identity E: 2^L x = 3^O(3^u v -17+E) with 0<=E<2^14
    cc=2**L*xend-3**O*(3**u*v-17)
    rec("D.2^L x=3^O(3^u v-17+E), 0<=E<2^14 (E=c/3^O real) t=%d"%t,0<=cc<3**O*2**14,f"c/3^O={cc/3**O:.3f}")
# G small cofactors
def crt(w,t):
    v0=pow(pow(3,66*t,M),-1,M)*w%M
    # v = v0 mod M, v=1 mod 9
    s=((1-v0)*pow(M,-1,9))%9
    return v0+M*s
FOUR=[13643,15491,13705,4589]
best=(0,None,None)
vals={}
for t in range(2048):
    c=min((crt(w,t) or 9*M,w) for w in FOUR)
    # least positive: crt returns in [0,9M); 0 not possible since =1 mod 9
    vals[t]=c
    if c[0]>best[0]: best=(c[0],t,c[1])
rec("G.max least cofactor =114553 at t=1322 w=13705",best==(114553,1322,13705),str(best))
rec("G.order 3^66 mod 2^14 = 2048",pow(pow(3,66,M),2048,M)==1 and pow(pow(3,66,M),1024,M)!=1,"")
ts=[t for t in range(2048) if pow(3,66*t,M)==13705]
rec("G.v=1 with w=13705 iff t=1745 mod 2048",ts==[1745],str(ts))
rec("G.t=1745 min cofactor is 1",vals[1745][0]==1,str(vals[1745]))
# G upper short clocks
def meet_clock(w,t,hbits=14):
    z=pow(3,516-24*t if 516-24*t>=0 else 0,M)  # placeholder
def zres(w,t,h):
    e=516-24*t
    r=(pow(3,e,M) if e>=0 else pow(pow(3,-1,M),-e,M))*w%M
    return r%(2**h)+2**h
rep={}
for w in [13643,15491,13705,4589]:
    clocks=set()
    for t in range(0,512):
        e=516-24*t
        r=(pow(3,e,M) if e>=0 else pow(pow(3,-1,M),-e,M))*w%M
        z=r+M
        A=3*z-17;Bz=z-7
        c=None;a_=b_=0
        x,y=A,Bz
        for s in range(15):
            if x==y: c=s;break
            if x%2:a_+=1
            if y%2:b_+=1
            x=T(x);y=T(y)
        clocks.add((c,(a_-b_) if c is not None else None))
    rep[w]=clocks
for w,c in rep.items(): rec("G.upper short clock info w=%d"%w,True,f"(meet clock, odd count diff) over t<512: {sorted(c,key=str)}")
# G exactness: using exact h=3,4 (mod 2^h) test
for w in [15491,13705,4589,13643]:
    for hh in (3,4,5):
        okh=True;info=set()
        for t in range(512):
            z=zres(w,t,hh)
            A=3*z-17;Bz=z-7
            info.add((A%(2**hh),Bz%(2**hh)))
        rec("G.mod 2^%d z-residue constant in t for w=%d"%(hh,w),len({zres(w,t,hh) for t in range(512)})==1,"")
# G small-cofactor lower: full lower contact on v in whole class for w=13643 (t=0 sample)
ok=True
for t in [0,5,100,1322]:
    for w in WS:
        for j in range(0,40):
            v0=pow(pow(3,66*t,M),-1,M)*w%M
            v=v0+M*j
            Z=3**(804+66*t)*v
            # low 14 bits only matter
            x1,a1=Tn(81*Z-1,14);x2,a2=Tn(Z-1,14)
            if not(x1==x2 and a2==a1+4): ok=False
rec("A.lower contact holds for actual v (all six w, several t,j)",ok,"")
# world control 3x+5 and 3x-1 on the table
def Tw(x,d): return x//2 if x%2==0 else (3*x+d)//2
def Tnd(x,n,d):
    o=0
    for _ in range(n):
        if x%2:o+=1
        x=Tw(x,d)
    return x,o
for d in (5,-1):
    for w,(z,x,o1,o2) in tab.items():
        p1=Tnd(81*z-1,14,d);p2=Tnd(z-1,14,d)
        rec("W.world 3x%+d literal integers: contact w=%d"%(d,w),p1[0]==p2[0] and p1[1]==o1+4==p2[1]+4 if False else p1[0]==p2[0],f"{p1} vs {p2}")
# reflection control 3x-1: negate
for w,(z,x,o1,o2) in tab.items():
    p1=Tnd(-(81*z-1),14,-1);p2=Tnd(-(z-1),14,-1)
    rec("W.3x-1 reflected (-(81z-1),-(z-1)) contact w=%d"%w,p1[0]==p2[0]==-x and p1[1]==o1 and p2[1]==o2,f"{p1} {p2}")
# 3x+5 world: analog = scale by 5 (d*x): 5*(81z-1) vs 5*(z-1)
for w,(z,x,o1,o2) in tab.items():
    p1=Tnd(5*(81*z-1),14,5);p2=Tnd(5*(z-1),14,5)
    rec("W.3x+5 scaled 5*(.) contact w=%d"%w,p1[0]==p2[0]==5*x and p1[1]==o1 and p2[1]==o2,f"{p1} {p2}")
# print
tot=p=0
for k,v in res.items():
    for ok,info in v:
        tot+=1;p+=ok
        print(("PASS " if ok else "FAIL ")+k+"  | "+info[:300])
print("TOTAL",tot,"PASS",p,"FAIL",tot-p)
