"""All merge points with positive gain along a model trunk from -1 (3x+1 or other q,c).
python3 -I gains.py "H1,k1 H2,k2 ..." [q c]   trunk = gap(H1) 1^k1 gap(H2) 1^k2 ...  (gap = 2,H-1 for q=3, H+1 else)
Prints for every launch i (shifted trunk) its height = max gain and the merge points."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as R
from greedy import words_to


def gap(H, q):
    return [2, H - 1] if q == 3 else [H + 1]


def merge_points(spec, q=3, c=1):
    w = []
    starts = []   # index in w where each excursion's gap starts
    for H, k in spec:
        starts.append(len(w))
        w += gap(H, q) + [1] * k
    x = R(-c, q - 2)
    out = []
    for t, e in enumerate(w, 1):
        x = (q * x + c) / 2 ** e
        ws = words_to(x, q, c, nmin=t + 1)
        if ws:
            ww = max(ws, key=len)
            seg = max(i for i, s in enumerate(starts) if s < t)
            out.append((t, len(ww) - t, seg, ww))
    return out, starts


if __name__ == "__main__":
    spec = [tuple(int(v) for v in p.split(',')) for p in sys.argv[1].split()]
    q = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    c = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    for i in range(len(spec)):
        mp, starts = merge_points(spec[i:], q, c)
        h = max((g for _, g, _, _ in mp), default=0)
        print(f"launch {i} (H={spec[i][0]}): height {h}; merges (t, gain, excursion index):",
              [(t, g, s) for t, g, s, _ in mp][:12])
