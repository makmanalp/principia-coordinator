"""a=4 constructed ks (constructed peak 1.79e8): any below-60 word / event word under cap 1e7?"""
import sys, time
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from construct import build
from search import min_event_peak
for a, ex, q in [(4, [("A2", 1)], 10), (4, [("A2", 1)], 8), (4, [("A3", 1)], 10)]:
    for n in range(1, 50):
        r = build(a, [q] * n, ex)
        if r and r[2]:
            break
    k, word, ok, peak, mx, fin = r
    t0 = time.time()
    b = min_event_peak(k, 1e7)
    print(f"a={a} ex={ex} q={q} k={k} constructed_peak={mx:.6g} | cap1e7: event={b['maxv'] is not None} below_any={b['below_any']} nodes={b['nodes']} ({time.time()-t0:.0f}s)", flush=True)
