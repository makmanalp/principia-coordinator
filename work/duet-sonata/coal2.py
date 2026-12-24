import sys
from coal import run
q=3; K=int(sys.argv[1]); S=int(sys.argv[2]); D=int(sys.argv[3])
ds, times = run(q, K, S, D, seed=7)
ks = [k for k in (10,20,40,80,160,320,640,1280,2560) if k <= K]
for DD in (1,3,7,15,31,63,127,255):
    if DD>D: break
    sub = [d for d in ds if abs(d) <= DD]
    mins = [min(times[d][i] for d in sub) for i in range(S)]
    print("min|d|<=%3d" % DD, " ".join("%.4f" % (sum(1 for t in mins if t > k)/S) for k in ks))
