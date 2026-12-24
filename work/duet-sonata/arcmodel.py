# Finite-size model for P(T > s t1): contraction time t_c ~ t1 + 3.8 sqrt(t1) Z2 ; level at t_c ~ N(0, t_c/2);
# survival after that ~ erf((|e| + kappa)/sqrt(tau)), tau = s t1 - t_c  (Brownian first passage, variance rate 1/2,
# kappa = harmonic capacity of a level-zero state, estimated ~ 8..12 from fixed-offset data).
import math, random
rnd = random.Random(1)
Z = [(rnd.gauss(0,1), rnd.gauss(0,1)) for _ in range(40000)]
ss = [1.0,1.25,1.5,2,3,4,6,9]
data = {96:[.956,.917,.879,.823,.748,.699,.627,.553], 289:[.958,.897,.852,.775,.677,.609,.531,.450],
        1157:[.981,.887,.815,.716,.599,.527,.438,.360], 4626:[.985,.848,.745,.637,.507,.447,.349,.277]}
def model(t1, s, kappa, smear=3.8):
    acc = 0.0
    for z, z2 in Z:
        tc = max(1.0, t1 + smear*math.sqrt(t1)*z2)
        tau = s*t1 - tc
        if tau <= 0: acc += 1.0; continue
        e = abs(z)*math.sqrt(tc/2)
        acc += math.erf((e + kappa)/math.sqrt(tau))
    return acc/len(Z)
for kappa in (0, 6, 9, 12):
    print("kappa =", kappa)
    for t1 in (96, 289, 1157, 4626):
        print("  t1=%5d model:" % t1, " ".join("%.3f" % model(t1, s, kappa) for s in ss))
        if kappa == 12: print("          data :", " ".join("%.3f" % v for v in data[t1]))
print("arcsine     :", " ".join("%.3f" % (1 if s<=1 else 2/math.pi*math.asin(1/math.sqrt(s))) for s in ss))
