"""Launch height of the first run in (k1,H1),(k2,H2): python3 -I scan.py k1 k2 H2 H1min H1max [q c]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi import run
k1, k2, H2, a, b = (int(v) for v in sys.argv[1:6])
q = int(sys.argv[6]) if len(sys.argv) > 6 else 3
c = int(sys.argv[7]) if len(sys.argv) > 7 else 1
print(f"(k1,H1),(k2,H2) with k1={k1} k2={k2} H2={H2}: H1 | launch height | max height in excursion 1 | max in excursion 2 | budget")
for H1 in range(a, b + 1):
    prof, budget = run([(k1, H1), (k2, H2)], q, c, verbose=False)
    L1 = k1 + (2 if q == 3 else 1)
    print(H1, '|', prof[0], '|', max(prof[:L1]), '|', max(prof[L1:]), '|', budget, flush=True)
