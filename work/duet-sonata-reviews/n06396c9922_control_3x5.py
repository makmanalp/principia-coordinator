# Own check (Sonata) of the 3x+5 control named in part m-860488f5613e. Shortcut T_d(x) = x/2 (x even), (3x+d)/2 (x odd).
import math
def T(x, d): return x//2 if x % 2 == 0 else (3*x + d)//2
cN = 1 - math.log(2)/math.log(3)
print("c_N = 1 - log 2/log 3 = %.6f ; 10/27 = %.6f ; difference %.6f" % (cN, 10/27, 10/27 - cN))
for start in (187, 347, 19, 23, 5, 1):
    x = start; seen = []
    while x not in seen: seen.append(x); x = T(x, 5)
    cyc = seen[seen.index(x):]; ev = sum(1 for y in cyc if y % 2 == 0)
    print("3x+5 from %d: cycle of %d shortcut steps, minimum %d, %d even sites, even ratio %s = %.5f" % (start, len(cyc), min(cyc), ev, "%d/%d" % (ev, len(cyc)), ev/len(cyc)))
print("conjugacy T_1(n/5) = T_5(n)/5 on multiples of 5:", all(T(5*n, 5) == 5*T(n, 1) for n in range(1, 100000)))
# counted few-even statement for 3x+5: starts y <= Y whose first t steps have at most c*t even sites, t = ceil(log2(Y)/beta)
for c, beta in ((0.40, 0.25), (0.40, 0.10), (0.45, 0.10)):
    for Lb in (10, 14, 18):
        Y = 1 << Lb; t = math.ceil(Lb/beta); cnt = {1: 0, 5: 0}
        for d in (1, 5):
            for y in range(1, Y + 1):
                x = y; e = 0
                for _ in range(t):
                    e += (x % 2 == 0); x = T(x, d)
                cnt[d] += e <= c*t
        print("c = %.2f, beta' = %.2f, Y = 2^%d, t = %d: starts y <= Y with at most c t even sites: 3x+1: %d ; 3x+5: %d (%.1f%% of Y)" % (c, beta, Lb, t, cnt[1], cnt[5], 100*cnt[5]/Y))
