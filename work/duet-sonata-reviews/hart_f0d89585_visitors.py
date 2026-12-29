# Partial test (Sonata): capped inverse search for a start 0 < z < m meeting T^i m at a date i <= N, values <= 2^CAP * m only.
# Not all-depth: it can find visitors, not exclude ones that rise above the cap.
import random, sys
src = open("hart_f0d89585_exit.py").read().split("rng = random.Random(6)")[0]
exec(src)
def search(m, N, capbits, maxnodes=3*10**6):
    orb = [m]
    for _ in range(N): orb.append(T(orb[-1]))
    cap = m << capbits; seen = set(orb); stack = list(orb); nodes = 0
    while stack and nodes < maxnodes:
        z = stack.pop(); nodes += 1
        for c in ((2*z,) + (((2*z - 1)//3,) if z % 3 == 2 else ())):
            if c in seen or c > cap: continue
            seen.add(c)
            if c < m: return c, nodes, True
            stack.append(c)
    return None, nodes, not stack
CAP = int(sys.argv[1]); rng = random.Random(8)
for label, cut in (("all dates before the last letter (i <= n - 1)", 1), ("through the exit (i <= n)", 0)):
    found = complete = 0; tot = 0; zs = []
    for trial in range(40):
        mid = "".join(rng.choice((A, B)) for _ in range(rng.randrange(0, 3)))
        m, n, w = member(P + B + B + mid + Q, rng, extra_bits=6)
        z, k, done = search(m, n - cut, CAP); tot += 1; found += z is not None; complete += done
        if z: zs.append(m/z)
    print("%s, cap 2^%d m, 40 members: smaller visitor found: %d ; searches that exhausted the capped tree: %d%s" % (label, CAP, found, complete, (" ; m/z between %.2f and %.2f" % (min(zs), max(zs))) if zs else ""), flush=True)
