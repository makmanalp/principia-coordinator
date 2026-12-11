import sys
from fractions import Fraction
from chain import step
def run(start, forced, depth, targets):
    """exact DP; mass absorbed at merged (0,0) and at first hit of targets (after time 0)."""
    cur = {start: Fraction(1)}
    merged = Fraction(0); hit = {t: Fraction(0) for t in targets}
    for t in range(depth):
        nxt = {}
        bits = [forced[t]] if t < len(forced) else [0, 1]
        w = Fraction(1, len(bits))
        for (k, m), p in cur.items():
            for e in bits:
                s = step(k, m, e)
                if s == (0, 0): merged += p * w
                elif s in hit: hit[s] += p * w
                else: nxt[s] = nxt.get(s, 0) + p * w
        cur = nxt
        yield t + 1, merged, dict(hit), sum(cur.values()), len(cur)
if __name__ == "__main__":
    D = int(sys.argv[1])
    print("gap two start (0,-2): first event merge / return (0,-2) / swapped (0,2) / open / #states")
    for t, mg, h, op, n in run((0, -2), [], D, [(0, -2), (0, 2)]):
        if t >= 18 or t <= 6: print(t, float(mg), float(h[(0, -2)]), float(h[(0, 2)]), float(op), n)
