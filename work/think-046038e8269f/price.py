# Exact EvenCoverActualParent.W (= ThreeLow224RankWindow.W 1) as coefficient*n, on integers and on affine forms.
D303=596135824484527865051498132901
D314=198711941494842621683832655278
D224=894792681431065613824751424460
W5=24583*2308*3073*3641**2
WEIGHT={5:W5,4:2308*3073*3641**2,3:3073*3641**2,2:3641**2,1:3641,0:1}
RATE=2097152000*W5; FEE=RATE*196609; MULT=2097152000*152*W5
MARKS=[(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def tier(n):
    if n%144==10: return 5
    if n%144==46: return 4
    if n%288==118: return 3
    if n%576==568: return 2
    if n%576==460: return 1
    return 0
def free(n): return all(n%m!=r for m,r in MARKS) and n%288!=28
def rankc(n): return WEIGHT[tier(n)] if free(n) else W5*152   # depends on n mod 576
def bottom(n): return n%288==244 or n%144==91 or n%288==82
def v2(x,cap=10**9):
    if x==0: return cap
    return (x & -x).bit_length()-1
def coef(n):
    """W(n) = coef(n)*n exactly (n>0)."""
    if n%288==244:
        k=n//288; q=56+72*k; v=v2(q)
        if v>=39: return 60831
        if 19<=v<27: return 1000*2097152
        return 1000*(128 if k%12==9 else 81)
    if n%144==91:
        if v2(3*n-1)>=23: return 1000*2097152
        return 1000*(122 if (n//144)%8==5 else 81)
    if n%288==82:
        h=n//288; q=46+162*h; v=v2(q)
        if v>=22: return 1000*2097152
        if v==2: return 1000*16384
        return 1000*(384 if h%4==3 else 243)
    return 1000*2097152*rankc(n)
def W(n): return coef(n)*n
def coef_form(i,c,e):
    """Upper bound K with W(n)<=K*n for every n=2^i 3^c z+e, z>=0; second value True if exact for all z.
    Needs c>=2. Decided from e mod 2^i and e mod 3^c only."""
    assert c>=2
    if i<7: return MULT,False
    m=e%1152
    if not bottom(m): return 1000*2097152*rankc(m),True
    if m%288==244:
        # q=56+72k=(n-20)/4
        v=v2(e-20)
        if v>=i: return 1000*2097152,False
        vq=v-2
        if vq>=39: return 60831,True
        if 19<=vq<27: return 1000*2097152,True
        if c>=3:
            k=((e%3456)-244)//288
            return 1000*(128 if k%12==9 else 81),True
        return 128000,False
    if m%144==91:
        v=v2(3*e-1)
        if v>=i: return 1000*2097152,False
        if v>=23: return 1000*2097152,True
        return 1000*(122 if (m//144)%8==5 else 81),True
    # 314: 16q=9n-2
    v=v2(9*e-2)
    if v>=i: return 1000*2097152,False
    vq=v-4
    if vq>=22: return 1000*2097152,True
    if vq==2: return 1000*16384,True
    return 1000*(384 if (m//288)%4==3 else 243),True
if __name__=="__main__":
    import random
    random.seed(7)
    # self-test: form bound is valid and exact flag is right
    for _ in range(200000):
        i=random.randint(7,45); c=random.randint(2,6)
        e=random.choice([91,82,244,460,10,46,118,568])+random.choice([144,288,576,1152])*random.getrandbits(random.randint(1,60))
        K,ex=coef_form(i,c,e)
        for z in (0,1,2,3,random.getrandbits(50)):
            n=(1<<i)*3**c*z+e
            k=coef(n)
            assert k<=K and (not ex or k==K),(i,c,e,z,k,K)
    for b,t in ((2**468*1-D303,81000),(2**468*10-D314,243000),(2**464*8-D224,81000)):
        assert coef(b)==t,(coef(b))
    print("price self-test OK")
