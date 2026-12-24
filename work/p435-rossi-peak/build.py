"""Build the N=15601 row-2 example from (5) and iterate it directly; brute-force check."""
import sys, time
sys.set_int_max_str_digits(0)
sys.path.insert(0, sys.argv[1])
from check import word, records, brute

d, N, b, c = 2, 15601, 64, 32
As, S = word(d, N)
es = [As[i + 1] - As[i] for i in range(N - 1)] + [S - As[-1]]
r = (S - N) // d
q = pow(r, -1, N)
print("S", S, "r", r, "q", q, "counts set", sorted(set(es)), "#large", sum(e == 3 for e in es))
C = sum(3 ** (N - 1 - i) << As[i] for i in range(N))
D = (1 << S) - 3 ** N
mod = (1 << (S + b)) * 3 ** c
x0 = C * pow(D, -1, mod) % mod
lo = C // D
if x0 <= lo:
    x0 += ((lo - x0) // mod + 1) * mod
print("x0 digits", len(str(x0)), "x0 > C/D:", D * x0 > C, "x0 mod 3:", x0 % 3, "C/D digits", len(str(lo)))
# direct iteration, shortcut map
x, steps, M, odd, ees = x0, 0, x0, 0, []
first = None
while True:
    if x & 1:
        x = (3 * x + 1) >> 1
        e = 1
        while not x & 1:
            M = max(M, x)
            x >>= 1; e += 1
        M = max(M, (3 * 0 + 0))  # no-op
        steps += e; odd += 1; ees.append(e)
        if first is None and x < x0:
            first = (odd, steps, x, M)
            break
        M = max(M, x)
m = first[2]
print("first odd below x0 at odd step", first[0], "shortcut step", first[1])
print("word matches (2):", ees == es)
from fractions import Fraction
print("m/x0 =", f"{float(Fraction(m, x0)):.14f}", " M/m =", f"{float(Fraction(M, m)):.11f}", " M<6m:", M < 6 * m)
print("rel drop % =", f"{float(Fraction(x0 - m, x0)) * 100:.6f}")
print("x_N == x0 mod 2^64 3^32:", (m - x0) % ((1 << b) * 3 ** c) == 0, " v2(m-x0)=", ((m - x0) & -(m - x0)).bit_length() - 1)
# check all shortcut states before step S are >= x0 (first descent of the shortcut orbit)
x, mn = x0, None
for t in range(S - 1):
    x = (3 * x + 1) >> 1 if x & 1 else x >> 1
    if x < x0:
        mn = t + 1; break
print("any shortcut state < x0 before step S:", mn)
# shared counts between starts 0 and q
share = 0
while share + q < N and es[share] == es[share + q]:
    share += 1
print("starts 0,q share", share, "counts; 2*3^share digits:", len(str(2 * 3 ** share)), "m > 2*3^share:", m > 2 * 3 ** share)
# continue to 1
x, st, sto = m, first[1], first[1]
ordinary = 0
x = x0; ordinary = 0; st = 0
while x != 1:
    if x & 1:
        x = (3 * x + 1) >> 1; st += 1; ordinary += 2
    else:
        x >>= 1; st += 1; ordinary += 1
print("to 1: shortcut steps", st, "ordinary steps", ordinary)
if len(sys.argv) > 2:
    t = time.time()
    X = int(sys.argv[2])
    for dd in (1, 2):
        cnt, ex = brute(dd, X)
        recs = set(records(dd, 70))
        okw = 0
        for x0_, w in ex:
            n = len(w)
            if n == 1:
                okw += w == (1 + dd,)
                continue
            A2, S2 = word(dd, n)
            ww = [A2[i + 1] - A2[i] for i in range(n - 1)] + [S2 - A2[-1]]
            okw += list(w) == ww
        print(f"row{dd}: qualifying {sum(cnt.values())}, lengths {sorted(cnt)}, all lengths records: {set(cnt) <= recs}, words match: {okw}/{len(ex)}")
    print("brute time", round(time.time() - t, 1))
