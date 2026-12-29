# Partial test (Sonata) of the all-depth delay claim of supplement D: members with n short returns (63, 7), a fixed exit, odd output at
# the exit, 5 | m. For each, search the inverse tree from every T^i m, 0 <= i <= N = 4 + 7 n, restricted to values <= CAP * m, for a
# start 0 < z < m. This is NOT all-depth: a helper that rises above CAP * m is not seen. It can only find meetings, not exclude them.
import random, sys
src = open("nb235f9f3ba_supd.py").read().split("rng = random.Random(4)")[0]
exec(src)
CAPBITS = int(sys.argv[1]); rng = random.Random(9)
def search(m, N, capbits):
    orb = [m]
    for _ in range(N): orb.append(T(orb[-1]))
    onorb = set(orb); cap = m << capbits; seen = set(orb); stack = list(orb); found = None; nodes = 0
    while stack:
        z = stack.pop(); nodes += 1
        for c in ((2*z,) + (((2*z - 1)//3,) if z % 3 == 2 else ())):
            if c in seen or c > cap or c == 0: continue
            seen.add(c)
            if c < m: return c, nodes
            stack.append(c)
    return None, nodes
for ex in EXIT:
    for n in (0, 1, 2, 3):
        tot = hit = 0; nodes = 0
        while tot < 150:
            m, i = build([(7, 4)] + [(63, 7)]*n + [ex], rng, extra_bits=8, five=True)
            if Tn(m, i) % 2 == 0: continue                      # odd output at the exit
            z, k = search(m, 4 + 7*n, CAPBITS); tot += 1; hit += z is not None; nodes += k
        print("exit %s, n = %d returns (N = %d): 150 members, smaller visitor found below 2^%d m at a date <= N: %d ; mean nodes searched %d" % (ex, n, 4 + 7*n, CAPBITS, hit, nodes//tot), flush=True)
