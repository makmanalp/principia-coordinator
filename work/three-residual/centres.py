# Rational-centre gates: x in Z[1/3] with x and 9x-1 both in the backward tree of 1 (shortcut map T
# extended to odd-denominator rationals), depth <= T.  Exact integer arithmetic: x = N/3^d.
import sys, pickle
T=int(sys.argv[1])
def norm(N,d):
    while d>0 and N%3==0: N//=3; d-=1
    return (N,d)
tree={(1,0):(0,0)}
front=[(1,0)]
for t in range(1,T+1):
    nf=[]
    for (N,d) in front:
        t0,o0=tree[(N,d)]
        a=(2*N,d)                      # even predecessor 2x
        if a not in tree: tree[a]=(t,o0); nf.append(a)
        b=norm(2*N-3**d,d+1)           # odd predecessor (2x-1)/3
        if b not in tree: tree[b]=(t,o0+1); nf.append(b)
    front=nf
print('nodes',len(tree),file=sys.stderr)
pairs=[]
for (N,d),(t1,o1) in tree.items():
    y=norm(9*N-3**d,d)
    if y in tree:
        t2,o2=tree[y]
        pairs.append((N,d,t1,o1,t2,o2))
pairs.sort(key=lambda p:(max(p[2],p[4]),p[1],p[0]))
pickle.dump(pairs,open('pairs_T%d.pkl'%T,'wb'))
print(len(pairs))
for p in pairs[:60]: print(p)
