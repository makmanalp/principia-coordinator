# Affine low-witness search. n = r + M t (t>=0), M = 2^A 3^B, r = 3 mod 8.
# Forms v = p + q t generically in the same Collatz component as n (undirected moves of the shortcut map T).
# D: some form with q<M, p<r  (n is never a component minimum, t>=0)
# L: some form m with M<=q<=2M, r<=p<=2r+1 (so n<=m<=2n+1), q%8==0, p%8==7  -> u=(m+1)/8 is a window witness by minimality alone
import sys
from collections import deque
A=int(sys.argv[1]); B=int(sys.argv[2]); DEPTH=int(sys.argv[3])
M=2**A*3**B
def classify(r):
    seen={(r,M)}; dq=deque([(r,M,0)]); D=False; L=None
    while dq:
        p,q,d=dq.popleft()
        if q<M and p<r: return 'D',(p,q)
        if L is None and M<=q<=2*M and r<=p<=2*r+1 and q%8==0 and p%8==7: L=(p,q)
        if d>=DEPTH: continue
        nx=[]
        if q%2==0:
            if p%2==0: nx.append((p//2,q//2))
            else: nx.append(((3*p+1)//2,3*q//2))
        if q<=64*M:
            nx.append((2*p,2*q))
            if q%3==0 and (2*p-1)%3==0: nx.append(((2*p-1)//3,2*q//3))
        for s in nx:
            if s not in seen: seen.add(s); dq.append((s[0],s[1],d+1))
    return ('L',L) if L else ('U',None)
cnt={'D':0,'L':0,'U':0}; ex=[]; exL=[]
for r in range(3,M,8):
    c,w=classify(r); cnt[c]+=1
    if c=='U' and len(ex)<12: ex.append(r)
    if c=='L' and len(exL)<6: exL.append((r,w))
tot=sum(cnt.values())
print('M=2^%d*3^%d depth %d residues(3 mod 8)=%d'%(A,B,DEPTH,tot),cnt)
print('L/(L+U)=%.4f'%(cnt['L']/(cnt['L']+cnt['U'])))
print('U examples',ex); print('L examples (r,(p,q))',exL)
