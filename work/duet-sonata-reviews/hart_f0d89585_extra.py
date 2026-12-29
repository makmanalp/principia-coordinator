import random, sys
src = open("hart_f0d89585_visitors.py").read().split("CAP = int(sys.argv[1])")[0]
sys.argv = [sys.argv[0], "12"]
exec(src)
rng = random.Random(8); rows = []
for trial in range(120):
    mid = "".join(rng.choice((A, B)) for _ in range(rng.randrange(0, 3)))
    m, n, w = member(P + B + B + mid + Q, rng, extra_bits=6)
    z, k, done = search(m, n - 1, 12)
    if z is None: continue
    orb = {}; x = m
    for i in range(n): orb.setdefault(x, i); x = T(x)
    kk = [0]; x = m
    for i in range(n): kk.append(kk[-1] + (x & 1)); x = T(x)
    x = z; r = 0; steps = 0
    while x not in orb: r += x & 1; x = T(x); steps += 1
    i = orb[x]; rows.append((n, i, m/z, r, kk[i], r - kk[i], steps - i))
print("120 members, cap 2^12 m, dates before the last letter: members with a smaller visitor found: %d" % len(rows))
for r in rows: print("   n = %d, meets at date %d, m/z = %.3f, odd steps of z %d, of m %d, extra odd count %d, extra steps %d" % r)
