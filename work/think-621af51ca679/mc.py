import random, sys, math
from chain import step
def mc(start, forced, n, Tmax, seed, marks):
    rnd = random.Random(seed)
    surv = {t: 0 for t in marks}; nog2 = 0; g2merge = 0; g2open = 0; neither = 0
    for _ in range(n):
        k, m = start; g = 0; done = False
        bits = rnd.getrandbits(Tmax)
        for t in range(Tmax):
            e = forced[t] if t < len(forced) else (bits >> t) & 1
            k, m = step(k, m, e)
            if k == 0:
                if m == 0: done = True; break
                if m == 2 or m == -2: g = 1
            if t + 1 in surv: surv[t + 1] += 1
        if done:
            for u in marks:
                if u > t + 1: pass
            if g: g2merge += 1
            else: nog2 += 1
        else:
            if g: g2open += 1
            else: neither += 1
    # surv[t] counted only pairs not merged by time t
    print("start", start, "n", n)
    for t in marks:
        s = surv[t] / n
        print("  t=%6d nonmerged=%.4f  nonmerged*sqrt(t)=%.3f" % (t, s, s * math.sqrt(t)))
    print("  at Tmax: merged_after_gap2 %.4f merged_no_gap2 %.4f gap2_open %.4f neither %.4f" % (g2merge / n, nog2 / n, g2open / n, neither / n))
marks = [25, 100, 300, 1000, 3000, 10000, 30000]
n = int(sys.argv[1])
mc((0, -2), [], n, 30000, 7, marks)
mc((1, 2), [0, 0], n, 30000, 8, marks)
