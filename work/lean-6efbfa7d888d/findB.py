import itertools, sys
S=666927
M9=3**9
p2=pow(2,S,M9)
hits=[]
for P in itertools.combinations(range(14),7):
    Kp=sum(3**(6-i)*2**p for i,p in enumerate(P))
    K=Kp+898933
    if K%M9!=p2: continue
    # decode K as 9-odd word
    r=K; q=[]; ok=True
    for i in range(9):
        if r<=0: ok=False;break
        v=(r&-r).bit_length()-1
        c=3**(8-i)
        # need r = c*2^v + 3*... ; term with smallest 2-power is c*2^v
        if (r>>v)%3 != c%3 and False: pass
        r-=c<<v
        q.append(v)
        if r<0: ok=False;break
    if not ok or r!=0: continue
    if q!=sorted(q) or len(set(q))<9: continue
    hits.append((P,K,q))
print(len(hits))
for P,K,q in hits:
    B=(2**S-K)//M9
    assert (2**S-K)%M9==0
    print(P,K,q,B%576, B%81, B%663552)
