# Independent audit of n-c407df3af1 (kolpakovalexander): gates, source forms, prices. Exact integers only.
import random
from fractions import Fraction
random.seed(20261210)
def T(x): return (3*x+1)//2 if x&1 else x//2
def It(x,k):
    for _ in range(k): x=T(x)
    return x
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def X(G,n): return 1+(n<<G)
def HE(G): H=35+G%2; return H,(G+7-H)//2
def JF(G): J=31+G%2; return J,(G+9-J)//2
def C(G,n): H,E=HE(G); return 4411+2**H*3**E*n
def D(G,n): J,F=JF(G); return 7444+2**J*3**F*n
# words: record the O/H word and check it is independent of n (parity guard) by comparing to word of other n
def word(x,k):
    w=''
    for _ in range(k): w+='O' if x&1 else 'H'; x=T(x)
    return w,x
def big(): return random.choice([1,3,5,7,2,4,6,random.randrange(1,10**6),random.getrandbits(200)|1,random.getrandbits(900)+1, 2**random.randrange(1,80)*random.randrange(1,99)])
bad=0; cnt=0
# --- transport OH(1+4x)=1+3x
for _ in range(2000):
    h=random.randrange(0,40); e=random.randrange(0,60); n=big()
    assert It(X(h+2*e,n),2*e)==1+2**h*3**e*n; cnt+=1
# --- gate C_G: Q(C_G) <-> (X_G <-> X_{G+1}); explicit merges, any n>0 (odd or even)
def gateC(G,n):
    H,E=HE(G); c=C(G,n)
    assert 2*E+28+G%2==G
    lo = It(c,33)==It(X(G,n),2*(E+13)) and It(c,33)==1+2**(H-33)*3**(E+13)*n
    if G%2==0: up = It(9*c-1,35)==It(X(G+1,n),2*(E+14)+1)==2+3**(E+15)*n
    else:      up = It(9*c-1,36)==It(X(G+1,n),2*(E+15))==1+3**(E+15)*n
    phys = c%144==91 and c%9==1 and v2(3*c-1)==4 and ((c-91)//144)%8==6
    return lo,up,phys
def gateD(G,n):
    J,F=JF(G); d=D(G,n)
    lo = It(d,29)==It(X(G,n),2*(F+10))==1+2**(J-29)*3**(F+10)*n
    if G%2==0: up = It(9*d-1,31)==It(X(G+1,n),2*(F+11)+1)==2+3**(F+12)*n
    else:      up = It(9*d-1,32)==It(X(G+1,n),2*(F+12))==1+3**(F+12)*n
    phys = d%288==244 and d%9==1 and v2(d//4-5)==6
    return lo,up,phys
for G in list(range(28,140))+[random.randrange(140,3000) for _ in range(60)]:
    for _ in range(12 if G<140 else 2):
        n=big(); r=gateC(G,n); cnt+=1
        if G>=32: assert all(r),(G,n,r)
        else: assert r[0] and r[1] and not gateC(G,1)[2],(G,r)
for G in list(range(22,140))+[random.randrange(140,3000) for _ in range(60)]:
    for _ in range(12 if G<140 else 2):
        n=big(); r=gateD(G,n); cnt+=1
        if G>=26: assert all(r),(G,n,r)
        else: assert r[0] and r[1] and not gateD(G,1)[2],(G,r)
print('gates OK, checks',cnt)
# parity-guard: the 33/35/36-step words of C_G and 9C_G-1 do not depend on n
for G in range(32,80):
    H,E=HE(G); k=35+G%2
    ws={ (word(C(G,n),33)[0],word(9*C(G,n)-1,k)[0]) for n in [1,2,3,big(),big(),big()]}
    assert len(ws)==1
    assert ws.pop()==(word(4411,33)[0],word(39698,k)[0])
# Ryan e=2 correspondence D_G=(27C_G+7)/16 for G>=32
for G in range(32,200):
    n=big(); assert 16*D(G,n)==27*C(G,n)+7
print('gates OK, checks',cnt)
# --- source forms
def phys224(j,n): # B=20+2^(j+2) n, need B%288==244, n odd
    B=20+2**(j+2)*n; return B if (B%288==244 and n%2==1) else None
def phys303(a,n):
    if n%2==0 or (2**a*n+1)%3: return None
    B=(2**a*n+1)//3; return B if B%144==91 else None
def phys314(a,n):
    if n%2==0 or (16*2**a*n+2)%9: return None
    B=(16*2**a*n+2)//9; return B if B%288==82 else None
def members(f,h,count,start=1,rnd=False):
    out=[]; n=start|1
    if rnd: n=(random.getrandbits(300)|1)
    while len(out)<count:
        B=f(h,n)
        if B: out.append((n,B))
        n+=2
    return out
sc=0
for j in list(range(3,120))+[500,1001]:
    for n,B in members(phys224,j,3)+members(phys224,j,2,rnd=True):
        assert v2(B//4-5)==j
        if j>=4: assert It(B,6)==1+3*2**(j-4)*n
        if j>=4 : assert It(B,6)==It(X(j-2,n),2) 
        if j>=20:
            assert It(9*B-1,22)==1+3**11*2**(j-20)*n==It(X(j+2,n),22); sc+=1
        else:
            # below j=20 the 22-step upper word must differ from that of 179 (form not asserted)
            pass
for a in list(range(4,120))+[500,1001]:
    for n,B in members(phys303,a,3)+members(phys303,a,2,rnd=True):
        assert v2(3*B-1)==a and T(B)==X(a-1,n) and It(9*B-1,1)==1+3*2**(a-1)*n==It(X(a+1,n),2); sc+=1
for a in list(range(1,120))+[500,1001]:
    for n,B in members(phys314,a,3)+members(phys314,a,2,rnd=True):
        assert v2((9*B-2)//16)==a and It(B,4)==X(a,n) and It(9*B-1,4)==1+9*2**a*n==It(X(a+4,n),4) and word(B,4)[0]=='HOHO' and word(9*B-1,4)[0]=='OHOH'; sc+=1
print('source forms OK',sc)
# heights exhausted? every physical parent has j>=3 / a>=4 / a>=1
assert all(v2((244+288*k)//4-5)>=3 for k in range(10**4)) and all(v2(3*(91+144*i)-1)>=4 for i in range(10**4)) and all(v2((9*(82+288*h)-2)//16)>=1 for h in range(10**4))
# --- prices at the original wallet: rank(Bottom parent)=value (landed rank_bottom), so need helper < B for every gate
rows={'224':(phys224,lambda j:range(j-2,j+2),lambda j,n:20+2**(j+2)*n),
      '303':(phys303,lambda a:range(a-1,a+1),None),
      '314':(phys314,lambda a:range(a,a+4),None)}
def nmin(f,h,k=1):
    return members(f,h,k)
def holds_all_n(row,helper,h):
    """exact: helper(G,n)<B(h,n) for all physical n. B and helper are affine in n -> check slope sign and smallest physical n."""
    f,gates,_=rows[row]
    (n1,B1),(n2,B2)=members(f,h,2)
    ok=True
    for G in gates(h):
        if (helper is C and G<32) or (helper is D and G<26): return False
        g1=B1-helper(G,n1); g2=B2-helper(G,n2)
        slope=Fraction(g2-g1,n2-n1)
        if not (g1>0 and slope>=0): ok=False
    return ok
res={}
MINH={'224':3,'303':4,'314':1}
for row in rows:
    for name,helper in (('303 helpers C_G',C),('224 helpers D_G',D)):
        tab=[h>=MINH[row] and holds_all_n(row,helper,h) for h in range(0,400)]
        first=min(h for h in range(400) if all(tab[h:]))
        res[(row,name)]=first
        # monotone tail proof: slope coefficient ratio grows by 4/3 per +2 in height; verify both parity bases positive -> all larger heights
        print(row,name,'cutoff (holds for all h>=, all physical n, tested h<400):',first,'| last failing height:',first-1, '| any isolated pass below:',[h for h in range(first) if tab[h]])
# brute-force confirmation with real members around each cutoff
for (row,name),h0 in res.items():
    f,gates,_=rows[row]; helper=C if 'C_G' in name else D
    for h,expect in ((h0-2,False),(h0-1,False),(h0,True),(h0+1,True),(h0+2,True),(h0+37,True)):
        mem=members(f,h,40)+members(f,h,10,rnd=True)+members(f,h,5,start=10**9)
        okall=all(helper(G,n)<B for n,B in mem for G in gates(h))
        fails=[(n) for n,B in mem if not all(helper(G,n)<B for G in gates(h))]
        assert okall==expect,(row,name,h,okall)
        if not expect: print('  ',row,name,'height',h,'fails for',len(fails),'of',len(mem),'members; smallest failing n =',fails[0])
print('price cutoffs confirmed by brute force')
# end-to-end at the cutoffs: full chain Q(B) from purchased gates, all facts checked on actual integers
e2e=0
for row,h0 in (('224',57),('303',70),('314',71)):
    f,gates,_=rows[row]
    for h in [h0,h0+1,h0+2,h0+3,h0+10,h0+51,4*h0+1]:
        for n,B in members(f,h,6)+members(f,h,3,rnd=True):
            for G in gates(h):
                c=C(G,n); assert 0<c<B and c%9==1 and c%144==91 and all(gateC(G,n)); e2e+=1
print('end-to-end helper checks',e2e)
# sharp-rank column (arithmetic only; multipliers as stated in the note: helper 81, 303 source 122, 314 source 243, 224 source >=81)
def sharp(row,helper,h,mult):
    f,gates,_=rows[row]; (n1,B1),(n2,B2)=members(f,h,2)
    for G in gates(h):
        if (helper is C and G<32) or (helper is D and G<26): return False
        g1=mult*B1-81*helper(G,n1); g2=mult*B2-81*helper(G,n2)
        if not(g1>0 and g2>=g1): return False
    return True
for row,mult in (('224',81),('303',122),('314',243)):
    for name,helper in (('C',C),('D',D)):
        tab=[h>=MINH[row] and sharp(row,helper,h,mult) for h in range(400)]
        print('sharp-rank arithmetic',row,name,'cutoff',min(h for h in range(400) if all(tab[h:])))
# residual count
print('residual levels', len(range(3,28)),len(range(4,27)),len(range(1,26)), len(range(3,28))+len(range(4,27))+len(range(1,26)))
for G in range(26,400):
    n=big(); d=D(G,n); assert v2(d//4-5)==6 and d%288==244
