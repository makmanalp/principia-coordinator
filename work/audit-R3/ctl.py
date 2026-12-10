import sys,random
sys.argv=sys.argv[:1]
exec(open('<repo>/work/audit-R3/audit.py').read().split("rays=load")[0])
def bank_lit(B,Z):
    R=log2(B+1)+1; hits=[]
    for d in range(R):
        N=(Z<<d)+1
        for h in range(R):
            u=N//3**h; y=(u<<h)-1
            if u>0 and y>0 and y+1==u<<h and 3**h*u==N and K*y<=B: hits.append((d,h))
    return hits
random.seed(1); pos=0
for trial in range(300):
    h=random.randint(28,45); d=random.randint(0,6)
    # plant 3^h u = 2^d Z + 1
    while True:
        u=random.randrange(1,3**6)
        if (3**h*u-1)%2**d==0: break
    Z=(3**h*u-1)>>d; B=Z if trial%2 else random.randrange(2,200)*Z//200+1
    if B>Z: B=Z
    a=bank(B,Z); b=bank_lit(B,Z); assert a==b,(a,b,h,d); pos+=bool(a)
for trial in range(300):
    B=random.getrandbits(random.randint(20,90))|1<<19; Z=random.choice([B,6*B-1])
    assert bank(B,Z)==bank_lit(B,Z)
print('controls ok; planted positives found:',pos)
