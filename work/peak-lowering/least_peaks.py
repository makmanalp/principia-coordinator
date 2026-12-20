"""Least event peak m(k) for every census event k (cap-20000 census) plus the three known spike ks."""
import re, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from search import min_event_peak
ks = []
for f in sys.argv[1:]:
    ks += [int(m.group(1)) for m in re.finditer(r"^E (\d+)$", open(f).read(), re.M)]
ks = sorted(set(ks))
rows = []
for k in ks + [1130554, 662649, 72288]:
    cap = 20000 if k in ks else 400000
    b = min_event_peak(k, cap)
    m = b["maxv"] / (328 + 1152 * k)
    rows.append((k, m, len(b["word"])))
    print(k, f"{m:.3f}", len(b["word"]), flush=True)
ms = sorted(r[1] for r in rows)
for P in (400, 1000, 2500, 5000, 10000, 20000, 40000, 80000, 160000, 320000):
    print("N(m>%d)=%d" % (P, sum(1 for x in ms if x > P)))
