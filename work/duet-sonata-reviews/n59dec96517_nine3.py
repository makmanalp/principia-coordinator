# Disjointness across samples (Sonata), n-59dec96517: if the trees of two launches x, x' (both with h(z0) = h(z1) = 1) share a vertex,
# then their lists of the first 15 odd sites (indices 0..14) intersect. Exhaustive over odd x < LIMIT.
import sys
from n59dec96517_nine import build
def F(z):
    z = 3*z + 1
    while z % 2 == 0: z //= 2
    return z
LIMIT = int(sys.argv[1]); owner = {}; shared = 0; viol = 0; launches = 0
lists = {}
for x in range(7, LIMIT, 8):                  # x = 7 mod 8 <=> h(z0) = h(z1) = 1
    z = [x]
    for _ in range(14): z.append(F(z[-1]))
    assert 4*(z[2] + 1) == 9*(x + 1)
    if len(set(z[:11])) < 11: continue        # a repetition (cycle through 1): not an exiting launch
    launches += 1; lists[x] = set(z)
    V, spine, sib, _ = build(z[2])
    for q in range(2, 10):
        V[spine[q]]["val"] = z[q]
        for k, j in zip((1, 2, 3), sib[q]): V[j]["val"] = 4**k * z[q] + (4**k - 1)//3
    for v in V:
        o = owner.setdefault(v["val"], [])
        for x2 in o:
            shared += 1
            if not (lists[x] & lists[x2]): viol += 1
        o.append(x)
print("odd launches x = 7 mod 8 below %d with 11 distinct first sites: %d ; pairs of trees sharing a vertex: %d ; of these with disjoint 15-site lists: %d" % (LIMIT, launches, shared, viol))
