# Duet Fugue: check Lemma R of n-f2d1a2e084 by direct simulation of the date map.
import random
def check(K,S):
    assert 11*K<7*S and 5*S<8*K
    d=2*K-S; M=2*S-3*K; rho=8*K-5*S
    assert 0<rho<M<d
    b=lambda u:(u+S)//K
    T=lambda u:u+S-b(u)*K
    ok=True
    for v in range(M):
        seq=[v]; 
        for _ in range(7): seq.append(T(seq[-1]))
        cl=[b(u) for u in seq]
        if v>=rho:
            ok &= cl[:5]==[1,2,1,2,2] and seq[5]==v-rho and all(not(0<=u<M) for u in seq[1:5])
        else:
            ok &= cl[:7]==[1,2,1,2,1,2,2] and seq[7]==v+M-rho and all(not(0<=u<M) for u in seq[1:7])
    # [0,M) = ranks whose two preceding dates both have clock 2
    Tinv={T(u):u for u in range(K)}
    assert len(Tinv)==K
    S2={w for w in range(K) if b(Tinv[w])==2 and b(Tinv[Tinv[w]])==2}
    ok &= S2==set(range(M))
    # block ending at j: length 7 iff j>=M-rho, start (j+rho)%M
    for j in range(M):
        v=(j+rho)%M; l=5 if v>=rho else 7
        ok &= (l==7)==(j>=M-rho)
    return ok, M, rho
for K,S in [(306,485),(665,1054),(15601,24727),(31867,50508),(971,1539),(2248,3563)]:
    if 11*K<7*S and 5*S<8*K: print(K,S,check(K,S))
