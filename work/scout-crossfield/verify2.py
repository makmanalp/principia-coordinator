"""Independent replay of res_*.json: every identity on N members per class, and the rank condition
W(g) < W(v) pointwise (t>=1), W(x) = mu(minimal closed helper class containing x) * x, else x."""
import sys, json, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from game2 import replay
d = json.load(open(sys.argv[1])); N = int(sys.argv[2]) if len(sys.argv) > 2 else 300
lev = {(p, v0): Fr(mu) for p, v0, ch, mu in d["rows"]}
P = d["P"]
def W(x):
    for q in range(1, P + 1):
        m = lev.get((q, x % (1 << q)))
        if m is not None and x >= (1 << q):   # t>=1 members only; t=0 members are base cases (rank x)
            return m * x
    return Fr(x)
bad = 0; inst = 0; lifted = 0; maxratio = Fr(0)
for p, v0, ch, mu in d["rows"]:
    for v, gs in replay(v0, p, [tuple(c) for c in ch], N):
        if v < (1 << p): continue      # t=0 base case
        inst += 1
        for g in gs:
            assert g > 0
            if not W(g) < W(v): bad += 1
            if g >= v: lifted += 1
            maxratio = max(maxratio, Fr(g, v))
print(f"{sys.argv[1]}: classes {len(d['rows'])} instances {inst} rank violations {bad} calls with g>=v {lifted} max g/v {float(maxratio):.3f}")
