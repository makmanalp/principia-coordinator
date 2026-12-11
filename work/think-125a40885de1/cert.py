import sys
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def analyze(d,A,K=8):
    nodes=[r for r in range(d) if r%3] if d%3==0 else list(range(d))
    E={}
    for x in range(1,d*256):
        if x%d in nodes: E.setdefault(x%d,set()).add((x%2,T(x)%d))
    H=set(A)
    ch=True
    while ch:
        ch=False
        for r in nodes:
            if r in H: continue
            outs=E[r]
            tg=[b for p,b in outs if b!=r]
            # forced hit: all non-self targets in H, and self-loop (if any) is a run that must end
            if tg and all(b in H for b in tg): H.add(r); ch=True
    rem=set(nodes)-H
    inc={r:{a for a in rem for p,b in E[a] if b==r and a!=r} for r in rem}
    while True:
        dead=[r for r in rem if not (inc[r]&rem)]
        if not dead: break
        rem-=set(dead)
    tail=rem
    if not tail: return 'empty-tail',None
    M=d*2**K
    for x in range(2,M*4):
        if x%d not in tail: continue
        y=x;ok=False
        for j in range(1,K+1):
            y=T(y)
            if y%d in H: ok=True;break
            if y<x: ok=True;break
        if not ok: return 'fail',x
    return 'ok',sorted(tail)
d=int(sys.argv[1])
for a in range(d):
    if d%3==0 and a%3==0: continue
    print(a,analyze(d,[a]))
