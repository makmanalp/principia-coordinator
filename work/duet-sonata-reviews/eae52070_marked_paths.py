# Replay of the marked-group path counts in #general eae52070 (own code, Sonata; numpy int64, exact integers).
# States (d,a,c): 1 <= d <= CAP, a,c in {1,2,4}; valid iff (a == c and 2a | d) or (a != c and d = min(a,c) mod 2 min(a,c)).
# Edge at clock b: (d,a,c) -> (e,u,v) with 2^b e = 3d + c - a, 2a <= 2^b u, 2c <= 2^b v, target valid, 1 <= e <= CAP.
# Reverse pass: start with 1 on every valid state, process clocks from last to first, v[d,a,c] = sum over successors.
# Whenever the maximum exceeds 2^44, divide by 16 rounding up (and add 4 to the exponent). Report max and exponent.
import sys, math, numpy as np
CAP = int(sys.argv[2]) if len(sys.argv) > 2 else 2162688
LET = (1, 2, 4)
def clock_word(kind):
    r, n = (0, 359) if kind == "L" else (1, 306)
    return [(1054*i + r)//665 - (1054*(i-1) + r)//665 for i in range(1, n+1)]
d = np.arange(CAP+1, dtype=np.int64)
valid = {}
for a in LET:
    for c in LET:
        if a == c: m = (d % (2*a) == 0)
        else:
            mn = min(a, c); m = (d % (2*mn) == mn)
        m[0] = False; valid[(a, c)] = m
print("states:", sum(int(m.sum()) for m in valid.values()), flush=True)
def run(word):
    clocks = [b for k in word for b in clock_word(k)]
    v = {k: m.astype(np.int64) for k, m in valid.items()}
    e2 = 0
    for b in reversed(clocks):
        # S[(a,c)][e] = sum of v[e,u,v] over u with 2a <= 2^b u and v with 2c <= 2^b v
        new = {}
        cache = {}
        for a in LET:
            for c in LET:
                us = tuple(u for u in LET if 2*a <= (1 << b)*u); vs = tuple(w for w in LET if 2*c <= (1 << b)*w)
                key = (us, vs)
                if key not in cache:
                    s = np.zeros(CAP+1, dtype=np.int64)
                    for u in us:
                        for w in vs: s += v[(u, w)]
                    cache[key] = s
                s = cache[key]
                num = 3*d + (c - a)
                ok = valid[(a, c)] & (num % (1 << b) == 0)
                e = num >> b
                ok &= (e >= 1) & (e <= CAP)
                out = np.zeros(CAP+1, dtype=np.int64)
                out[ok] = s[e[ok]]
                new[(a, c)] = out
        v = new
        mx = max(int(x.max()) for x in v.values())
        if mx > (1 << 44):
            for k in v: v[k] = (v[k] + 15) >> 4
            e2 += 4
    mx = max(int(x.max()) for x in v.values())
    return len(clocks), mx, e2
for word in sys.argv[1].split(","):
    j, mx, e2 = run(word)
    print(word, "edges", j, "max", mx, "x 2^%d" % e2, " log3(max 2^e)/j = %.6f" % ((math.log(mx) + e2*math.log(2))/math.log(3)/j),
          " < .424 exactly:", (mx << e2)**1000 < 3**(424*j), flush=True)
