import random
random.seed(11)
def pre(n,K):
    s=[n]
    for _ in range(K):
        n = n>>1 if n%2==0 else (3*n+1)>>1
        s.append(n)
    return s
K=40; NS=1500
al=sorted({2**a*3**b for a in range(8) for b in range(5) if 2**a*3**b<=128})
cands=[(a,b) for a in al for b in range(-9,10)]
legA={c:0 for c in cands}; legC=dict(legA); both=dict(legA)
d40=d80=d160=0; uni=0; uni_new=0
for t in range(NS):
    g=random.getrandbits(400); w=23+162*g
    A=3*w+2; C=32*w+1
    assert A> 0
    B=82+576*g
    # sanity: A~B and C=9B-1
    assert C==9*B-1
    pA=pre(B,160); pC=pre(C,160)
    sA40=set(pA[:K+1]); sC40=set(pC[:K+1])
    m40=bool(sA40&sC40); m80=bool(set(pA[:81])&set(pC[:81])); m160=bool(set(pA)&set(pC))
    d40+=m40; d80+=m80; d160+=m160
    u=False
    for c in cands:
        x=c[0]*w+c[1]
        s=set(pre(x,K))
        a=bool(s&sA40); cc=bool(s&sC40)
        legA[c]+=a; legC[c]+=cc
        if a and cc: both[c]+=1; u=True
    uni+=u; uni_new+= (u and not m80)
print("direct B~9B-1 clocks<=40:",d40/NS,"<=80:",d80/NS,"<=160:",d160/NS)
print("union over third points (legs<=40):",uni/NS," triangle-but-not-direct80:",uni_new/NS)
print("top legA (c~B):",[(c,round(v/NS,3)) for c,v in sorted(legA.items(),key=lambda kv:-kv[1])[:12]])
print("top legC (c~9B-1):",[(c,round(v/NS,3)) for c,v in sorted(legC.items(),key=lambda kv:-kv[1])[:12]])
print("top both:",[(c,round(v/NS,3)) for c,v in sorted(both.items(),key=lambda kv:-kv[1])[:12]])
