"""Two waits words of length 4096 with the same record (root is a leaf) and max cumulative difference exactly 192."""
import importlib.util, sys
spec = importlib.util.spec_from_file_location("c4", sys.argv[1]); 
src = open(sys.argv[1]).read().split("tot = 0.5")[0] + "\n" + "def record" + open(sys.argv[1]).read().split("def record",1)[1].split("rng = random.Random")[0].split("GREEDY =")[0]
ns = {}; exec(src, ns)
B = 4096; m = B // 2
w = [4]*48 + [2]*(m-48) + [1]*96 + [2]*(B-m-96)
v = [1]*96 + [2]*(m-96) + [4]*48 + [2]*(B-m-48)
assert sum(w) == sum(v) == 2*B
rw, rv = ns['rec'](w), ns['rec'](v)
cw = cv = md = 0
for a, b in zip(w, v): cw += a; cv += b; md = max(md, abs(cw-cv))
print("records equal:", rw == rv, rw, " max|diff| =", md)
