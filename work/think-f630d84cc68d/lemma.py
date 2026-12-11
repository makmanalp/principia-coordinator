# exact check of Proposition A: T^i B = T^j(9B-1) with (i != j or odd counts not a=b+2) forces B <= 3^max(i,j);
# and an equal-clock, a=b+2 meeting at clock j holds on the whole class B + 2^j Z.
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
bad=0; uneq=0; eqc=0; tight=0
for B in range(1,60001):
    lo=[B]; up=[9*B-1]; ao=[0]; bo=[0]
    for k in range(60):
        ao.append(ao[-1]+(lo[-1]&1)); bo.append(bo[-1]+(up[-1]&1))
        lo.append(T(lo[-1])); up.append(T(up[-1]))
    for i in range(61):
        for j in range(61):
            if lo[i]==up[j]:
                if i==j and ao[i]==bo[j]+2:
                    eqc+=1
                    for s in (1,2,3,12345):
                        B2=B+(s<<j); x=B2; y=9*B2-1
                        for k in range(j): x=T(x); y=T(y)
                        if x!=y: bad+=1
                else:
                    uneq+=1
                    if B>3**max(i,j): bad+=1
                    if 3*B>3**max(i,j): tight+=1
print('B<=60000, clocks<=60: equal-slope meetings',eqc,'other meetings',uneq,'violations',bad,'others with B>3^(max-1)',tight)
