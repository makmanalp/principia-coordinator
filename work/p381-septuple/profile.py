import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict, Counter
from layered import B, chans
k = int(sys.argv[1])
layer = {(B(k), 1 << 30): 1}
for j in range(k + 1):
    new = defaultdict(int)
    for (P, cap), mult in layer.items():
        for q, Pn in chans(P, cap):
            new[(Pn, q)] += mult
    layer = new
    n = k - j - 1
    ss = Counter(q - (n + 1) for P, q in layer)
    if j % 4 == 0 or j == k:
        print(j, "width", len(layer), "s-range", min(ss), max(ss), "top s", ss.most_common(4))
