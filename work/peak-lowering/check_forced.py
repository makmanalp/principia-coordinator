"""For constructed ks: least max(V)/V0 over below-60 event words (cap = 1.0001 * constructed peak)."""
import sys, time
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from construct import build
from search import min_event_peak

cases = [(3, [("A2", 2)], q) for q in (5, 6, 7, 8, 10)] + [(4, [("A2", 1)], q) for q in (6, 8, 10)] + [(4, [("A3", 1)], 8)]
for a, ex, q in cases:
    for n in range(1, 50):
        r = build(a, [q] * n, ex)
        if r and r[2]:
            break
    k, word, ok, peak, mx, fin = r
    t0 = time.time()
    lowcap = min_event_peak(k, 1.28e6)
    full = min_event_peak(k, mx * 1.0001)
    print(f"a={a} ex={ex} q={q} k={k} constructed_peak={mx:.6g} | cap1.28e6: event={lowcap['maxv'] is not None} below_any={lowcap['below_any']} nodes={lowcap['nodes']} | min event maxV/V0 = {full['maxv']/(328+1152*k):.6g} nodes={full['nodes']} ({time.time()-t0:.1f}s)", flush=True)
