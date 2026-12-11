import sys
from chain import step
# tower arms x=c-1, y=3c-1=3x+2, c=1 mod 4 (x=0 mod 4): start (1,2), forced bits 0,0.
# also total merge mass from gap two. integer masses scaled by 2^D.
def run(start, forced, D, label):
    cur = {(start[0], start[1], 0): 1 << D}
    mg = [0, 0]
    for t in range(D):
        nxt = {}
        bits = [forced[t]] if t < len(forced) else [0, 1]
        sh = 0 if len(bits) == 1 else 1
        for (k, m, g), p in cur.items():
            q = p >> sh
            for e in bits:
                k2, m2 = step(k, m, e)
                if k2 == 0 and m2 == 0: mg[g] += q; continue
                g2 = 1 if (g or (k2 == 0 and abs(m2) == 2)) else 0
                key = (k2, m2, g2); nxt[key] = nxt.get(key, 0) + q
        cur = nxt
        if t + 1 >= D - 4 or t + 1 in (20, 22):
            o1 = sum(p for (k, m, g), p in cur.items() if g); o0 = sum(cur.values()) - o1
            S = float(1 << D)
            print(label, "t=%d merged_after_gap2=%.5f merged_no_gap2=%.5f gap2_open=%.5f neither=%.5f states=%d" % (t + 1, mg[1] / S, mg[0] / S, o1 / S, o0 / S, len(cur)))
D = int(sys.argv[1])
run((1, 2), [0, 0], D, "tower")
run((0, -2), [], D, "gap2 ")
