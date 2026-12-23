import math,sys
def T(n,d): return n//2 if n%2==0 else (3*n+d)//2
g=math.log(3)/math.log(1.5)
worst={}
for d in range(1,400,2):
  if d%3==0: continue
  seen=set()
  for s in range(1,3*d+50):
    n=s; orb=[]
    for _ in range(4000):
      if n in seen: break
      orb.append(n); n=T(n,d)
      if n in orb: break
    else: continue
    for x in orb: seen.add(x)
    if n not in orb: continue
    cyc=orb[orb.index(n):]
    m=min(cyc); i=cyc.index(m); cyc=cyc[i:]+cyc[:i]
    if math.gcd(m,d)!=1: continue
    S=len(cyc); K=sum(x%2 for x in cyc); v=[x%2 for x in cyc]
    lam=S-K*math.log2(3)
    mu=math.log2(m)+lam
    a=math.log2((3*m+d)/(2*m)); gm=1+1/a
    for L in range(1,S+1):
      w=set(tuple(v[(t+j)%S] for j in range(L)) for t in range(S))
      p=len(w)
      b1=min(S,g*(L-mu)-1); b2=min(S,gm*(L-math.log2(m))-1)
      if p<b1-1e-9 or p<b2-1e-9: print("VIOL",d,m,S,K,L,p,b1,b2)
    if lam>=1: worst.setdefault(d,[]).append((m,S,K,round(lam,2)))
cnt=sum(len(x) for x in worst.values()); print("cycles with lam>=1:",cnt)
for d in list(worst)[:8]: print(d,worst[d][:4])
print("needed shift c (p >= min(S, g(L-log2 m - c)-1)) vs lam, top:")
res=[]
for d in range(1,400,2):
  if d%3==0: continue
  seen=set()
  for s in range(1,3*d+50):
    n=s; orb=[]
    for _ in range(4000):
      if n in seen: break
      orb.append(n); n=T(n,d)
      if n in orb: break
    else: continue
    for x in orb: seen.add(x)
    if n not in orb: continue
    cyc=orb[orb.index(n):]; m=min(cyc); i=cyc.index(m); cyc=cyc[i:]+cyc[:i]
    if math.gcd(m,d)!=1: continue
    S=len(cyc); K=sum(x%2 for x in cyc); v=[x%2 for x in cyc]
    lam=S-K*math.log2(3); c=-9
    for L in range(1,S+1):
      p=len(set(tuple(v[(t+j)%S] for j in range(L)) for t in range(S)))
      if p<S: c=max(c,(L-math.log2(m))-(p+1)/g)
    res.append((c,lam,d,m,S,K))
res.sort(reverse=True)
for r in res[:12]: print([round(x,2) if isinstance(x,float) else x for x in r])
