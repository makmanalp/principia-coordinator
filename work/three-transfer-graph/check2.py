def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def D(G,n): return 7444 + 2**(31+G%2)*3**((G-22-G%2)//2)*n
def C(G,n):
    r=G%2; E=(G-28-r)//2; return 4411+2**(35+r)*3**E*n
# (a) concrete 314 parents with companion height j: 56+216h = 2^j n
def inst(j,cnt=40):
    out=[]; n=1
    while len(out)<cnt:
        v=2**j*n-56
        if v>0 and v%216==0: out.append((v//216,n))
        n+=1
    return out
for j in range(58,70):
    resD=[];resC=[]
    for h,n in inst(j):
        b=82+288*h
        assert v2(46+162*h)==2
        resD.append(all(D(G,n)<b for G in (j-2,j-1,j)))
        resC.append(all(C(G,n)<b for G in (j-2,j-1,j)))
    print(j,'D-gates all<b:',all(resD),any(resD),' C-gates:',all(resC),any(resC))
# (b) D_G = e=2 partner of C_G for G>=32
for G in range(32,70):
    for n in (1,2,3,5,9,10,77):
        d=D(G,n); c=C(G,n); assert 16*d==27*c+7
        m=(d-1)//9; assert d==1+9*m and 9*m%32==19 and 16*m%27==2 and 3*c==1+16*m and c<d
print("D_G=(27C_G+7)/16, e=2 guards hold, C_G<D_G (G>=32)")
# (c) gates' position in height-6 class and anton's dichotomy
for G in range(26,60):
    for n in (1,2,3,7):
        t=(D(G,n)-2836)//4608; assert (D(G,n)-2836)%4608==0 and t%8==1
print("every D_G(n): t=1 mod 8 in B=2836+4608t (outside leaf t=0 mod 4 and outside the e=1 merge class t=5 mod 8)")
# anton's words
def run(x,w):
    for ch in w:
        if ch=='H': assert x%2==0; x//=2
        else: assert x%2==1; x=(3*x+1)//2
    return x
for t in range(0,3000):
    B=2836+4608*t; Cc=532+864*t
    assert run(B,'HHOH')==Cc
    x=1346+2187*t
    assert run(9*B-1,'OOHHOHHHH')==x and run(9*Cc-1,'OOHHO')==3*x+2
print("anton words ok: B-HHOH->C; U_B->x, U_C->3x+2")
