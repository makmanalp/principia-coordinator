# Exact-integer checks for Rozier-Terracol paradoxical sequences vs stay-up words / X_0.
# T = shortcut map. Omega_j(m) paradoxical iff m>2, 3^q < 2^j, T^j(m) >= m (trivial-cycle repeats excluded).
import sys
from fractions import Fraction
N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
def T(n): return (3*n+1)//2 if n & 1 else n//2
def orbit_to_one(n):
    o = [n]
    while n != 1:
        n = T(n); o.append(n)
    return o
para = []  # (m, j, q, end)
for m in range(3, N+1):
    o = orbit_to_one(m); q = 0
    for j in range(1, len(o)):
        if o[j-1] & 1: q += 1
        if o[j] >= m and 3**q < 2**j:
            para.append((m, j, q, o[j]))
small = [p for p in para if p[0] <= 4614]
print("N =", N, "paradoxical total:", len(para), "with m<=4614:", len(small),
      "distinct starters:", len({p[0] for p in para}), "max starter:", max(p[0] for p in para))
from collections import Counter
print("(j,q) counts:", sorted(Counter((p[1], p[2]) for p in para).items()))
# (1) padded dictionary: Omega_{j+k}(2^k n) paradoxical  <=>  C_j(n) < 2^k <= T^j(n)/n   (n = odd core)
#     and k is then forced: k = ceil(a*log2 3) - j  (smallest k with 3^a < 2^(j+k)).
pset = {(p[0], p[1]) for p in para}
pred = set()
for n in range(1, N+1, 2):
    o = orbit_to_one(n) if n > 1 else [1]
    a = 0
    for j in range(1, len(o)):
        if o[j-1] & 1: a += 1
        # all k>=0 with 3^a < 2^(j+k) and 2^k * n <= T^j(n)
        k = 0
        while (2**k) * n <= o[j]:
            if 3**a < 2**(j+k) and (2**k)*n <= N and (2**k)*n > 2:
                pred.add(((2**k)*n, j+k))
            k += 1
print("padded dictionary reproduces list exactly:", pred == pset, len(pred))
# also: is k unique minimal (i.e. 3^a >= 2^(j+k-1))?  count by k and by 'core coefficient >1'
kc = Counter(); coreup = 0; sharp = 0
for (m, J, q, e) in para:
    k = (m & -m).bit_length() - 1; n = m >> k; j = J - k
    kc[k] += 1
    if 3**q > 2**j: coreup += 1          # core window has coefficient > 1 (a stay-up END time for the core)
    if k == 0 or 3**q >= 2**(J-1): sharp += 1
print("v2(start) distribution:", sorted(kc.items()), "| core coefficient C_j(n)>1:", coreup, "| k minimal:", sharp)
# (2) relation to X_0 = {n : T^i n >= n for all i <= size(n)} and to word-stay-up W
def size(n): return n.bit_length()
def in_X0(n):
    x = n
    for i in range(size(n)):
        x = T(x)
        if x < n: return False
    return True
def word_up(n):
    x = n; a = 0
    for i in range(1, size(n)+1):
        if x & 1: a += 1
        x = T(x)
        if 3**a < 2**i: return False
    return True
starters = sorted({p[0] for p in para})
print("starters in X_0:", sum(in_X0(m) for m in starters), "of", len(starters),
      "| odd starters:", sum(m & 1 for m in starters),
      "| odd cores in X_0:", sum(in_X0(m >> ((m & -m).bit_length()-1)) for m in starters))
print("paradoxical with j <= size(start):", [(p[0], p[1]) for p in para if p[1] <= size(p[0])])
print("start is the minimum of its window (C3/CST violation):",
      [(p[0], p[1]) for p in para if min(orbit_to_one(p[0])[:p[1]+1]) == p[0]])
mism = [n for n in range(3, N+1) if in_X0(n) != word_up(n)]
print("X_0 vs stay-up word mismatches for 3<=n<=N:", mism[:10], len(mism))
# (3) all windows pass through 11 or 103?
print("windows containing 11 or 103:", sum(1 for p in para if {11,103} & set(orbit_to_one(p[0])[:p[1]+1])), "of", len(para))
# (4) sharpened Thm 3.2 condition: for odd n, a>=1, j=j_a(n) (step after a-th odd term), b=ceil(a log2 3):
#     if j<=b then Omega_b(2^(b-j) n) paradoxical <=> 2^b * n <= 2^j * T^j(n)  (<=> frac(-a log2 3) <= delta_j).
#     R-T's sufficient condition: j<b and 2^b - 3^a < 2^b/(4n). Count both.
cnt_exact = cnt_rt = 0; bad = 0
for n in range(3, min(N, 20000)+1, 2):
    o = orbit_to_one(n); a = 0
    for j in range(1, len(o)):
        if not (o[j-1] & 1): continue
        a += 1
        b = 1
        while 2**b < 3**a: b += 1
        if j > b: continue
        ex = (2**b) * n <= (2**j) * o[j]
        rt = j < b and (2**b - 3**a) * 4 * n < 2**b
        if rt and not ex: bad += 1
        if ex and (2**(b-j))*n <= N:
            cnt_exact += 1
            if ((2**(b-j))*n, b) not in pset: bad += 1
        if rt: cnt_rt += 1
print("odd n<=20000: windows ending right after an odd step given by exact criterion:", cnt_exact,
      "| by R-T's sufficient condition:", cnt_rt, "| violations:", bad)
