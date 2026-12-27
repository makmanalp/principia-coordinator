import sys, time, pickle, math
sys.path.insert(0, '.')
import numpy as np, engine as E
tag = sys.argv[1] if len(sys.argv) > 1 else "16"
layers = pickle.load(open("layers_%s.pkl" % tag, "rb"))
init = layers[53][0]
def log(*a): print(*a, flush=True)
t0 = time.time(); st = [0, 0, 0]
ones = {z: np.ones((E.MOD, E.MOD)) for z in init}
T1 = E.T_return(53, layers, ones, st)
log("T_53(1) done in %.0fs; child lookups direct/omitted/missing copies: %s" % (time.time() - t0, st))
mx = max(a.max() for a in T1.values()); mn = min(a[a > 0].min() for a in T1.values() if (a > 0).any())
log("T_53(1): max 2^%.3f, min positive 2^%.3f, zero entries %d of %d" % (math.log2(mx), math.log2(mn), sum(int((a == 0).sum()) for a in T1.values()), E.MOD*E.MOD*len(T1)))
v = {z: np.maximum(2.0**-50, 2.0**-150 * a) for z, a in T1.items()}

res = {}
for n in (53, 41):
    t1 = time.time(); st = [0, 0, 0]
    Tv = E.T_return(n, layers, v, st)
    ratio = max(float((Tv[z]/v[z]).max()) for z in init)
    res[n] = ratio
    log("T_%d(v): max ratio = 2^%.6f = %.6f * 2^%d ; log3 = %.5f ; %.0fs ; lookups %s" % (n, math.log2(ratio), ratio/2.0**math.floor(math.log2(ratio)), math.floor(math.log2(ratio)), math.log(ratio)/math.log(3), time.time() - t1, st))
ref = {53: (17790200000, 99, 83.9456), 41: (32794200000, 68, 64.9435)} if E.H == 4 else {53: (25016500000, 103, 86.7795), 41: (22157600000, 72, 67.1102)}
for n in (53, 41):
    m, e, lg = ref[n]
    log("return %d: note's multiplier %d * 2^%d = 2^%.6f (log3 %.4f) ; mine 2^%.6f ; mine <= note's: %s" % (n, m, e, math.log2(m) + e, lg, math.log2(res[n]), res[n] <= m * 2.0**e))
# per-date Phi with the replayed L multipliers
L = {53: math.log(22748900000 * 2.0**24)/math.log(3), 41: math.log(19856400000 * 2.0**11)/math.log(3)}
for n in (53, 41):
    log("Phi per date, %d-return: %.7f (note: < .548775)" % (n, (128*L[n] + 64*math.log(res[n])/math.log(3))/347/n))
