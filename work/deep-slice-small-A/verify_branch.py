# Replay of a cover certificate (exact integers), per top branch.  Usage: python3 -I verify_branch.py cert_file E0 branch
# (verify.py of think-dfe24d24b8ff, changed only so that a file holding the classes z = branch mod 3 is checked
#  to have total measure 1/3; branch 0 = whole file, measure 2/3.)
# Line: j r word t0 ; class z = r + 3^j t, t >= 0.  word = backward letters from z:
#   D: v -> 2v            (T(2v) = v)
#   I: v -> (2v-1)/3      (odd, T of it = v)
# Claims checked for every line, for ALL t >= 0 (coefficientwise):
#   end form m = p + q t has m = 67 mod 243, m = -1 mod 2^E0 (so m = 972k+67 with v2(243k+17) >= E0-2)
#   27K v > 4m+2 on every node v of the path (z and m included);  9K(2z-1) > 4m+2
# Cover: the classes are pairwise disjoint and their 3-adic measures sum to 2/3 (all z not divisible by 3).
import sys, random, hashlib
K = 196609
def T(n): return (3*n+1)//2 if n & 1 else n//2
fn, E0 = sys.argv[1], int(sys.argv[2]); BR = int(sys.argv[3]) if len(sys.argv) > 3 else 0
MOD = 243 * 2**E0
TR = next(x for x in range(67, 67+MOD, 243) if (x+1) % 2**E0 == 0)
rng = random.Random(20261209)
seen = {}; total = 0; JM = 40; n = 0; maxlen = 0; small = 0; maxratio = 0
h = hashlib.sha256()
for line in open(fn):
    h.update(line.encode())
    j, r, w, t0 = line.split(); j = int(j); r = int(r); assert t0 == '0'
    assert 0 < r < 3**j and r % 3 != 0 and (BR == 0 or r % 3 == BR)
    a, b = r, 3**j
    nodes = [(a, b)]
    for c in w:
        if c == 'D': a, b = 2*a, 2*b
        else:
            assert (2*a-1) % 3 == 0 and (2*b) % 3 == 0
            a, b = (2*a-1)//3, 2*b//3
            assert a % 2 == 1 and b % 2 == 0
        nodes.append((a, b))
    p, q = a, b
    assert p % MOD == TR and q % MOD == 0
    for (x, y) in nodes:
        assert 27*K*y >= 4*q and 27*K*x > 4*p+2
    assert 18*K*3**j >= 4*q and 9*K*(2*r-1) > 4*p+2
    # numeric replay on two random t
    for t in (0, rng.getrandbits(rng.choice((8, 64, 300)))):
        m = p + q*t; z = r + 3**j*t; v = m; lo = m
        for _ in w: v = T(v); lo = min(lo, v)
        assert v == z and 27*K*lo > 4*m+2 and 9*K*(2*z-1) > 4*m+2
        assert (m+1) % 4 == 0 and ((m+1)//4) % 243 == 17 and (m+1) % 2**E0 == 0
    seen[(j, r)] = 1; total += 3**(JM-j); n += 1; maxlen = max(maxlen, len(w))
    if p < 972*1366+67: small += 1
for (j, r) in seen:
    for i in range(1, j):
        assert (i, r % 3**i) not in seen
assert total == (2 if BR == 0 else 1) * 3**(JM-1)
# base range: every n < 2*10^6 reaches 1 (covers every m = 67 mod 972 with k < 1366 and its orbit)
ok = bytearray(2*10**6); ok[1] = 1
for s in range(2, 2*10**6):
    v = s
    while v >= s: v = T(v)
    assert ok[v]; ok[s] = 1
print("OK certs=%d maxword=%d certs_with_small_m(t=0)=%d sha256=%s" % (n, maxlen, small, h.hexdigest()))
