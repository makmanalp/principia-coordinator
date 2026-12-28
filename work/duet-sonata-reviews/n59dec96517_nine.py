# Own implementation (Sonata) of the nine-case certificate of F. Franz's n-59dec96517, written from the note's description.
# Odd-site map F z = (3z+1)/2^h. Spine z_2..z_9; each spine vertex z_q has three siblings 4^k z_q + (4^k - 1)/3 (k = 1,2,3; index f = 2k)
# with the same successor z_{q+1}. Below z_2 (indices (2,0)): from y with indices (q,f), the odd predecessor (2^(g+1) y - 1)/3 for
# 0 <= g <= 6 - f when integral, indices (q-1, f+g), down to q = -2. Capacity C = 4^(q+8-f) 9^(9-q); D = 9^10 4^7.
# Allocation: for q = -2..4 and each vertex u at level q (stated order), P = u and its next five vertices, t = min of the residual
# capacities on P, subtract t on P, total += 3 t.
import sys
D = 9**10 * 4**7
def build(z2):
    V = []                                    # dicts: q, f, C, succ (index), val, order key
    def add(q, f, val, succ): V.append({"q": q, "f": f, "C": 4**(q + 8 - f) * 9**(9 - q), "succ": succ, "val": val}); return len(V) - 1
    # spine and siblings, top down so successors exist
    spine = {}
    for q in range(9, 1, -1): spine[q] = add(q, 0, None, spine.get(q + 1))
    sib = {q: [add(q, 2*k, None, spine.get(q + 1)) for k in (1, 2, 3)] for q in range(2, 10)}
    V[spine[2]]["val"] = z2
    order_low = []                            # depth-first order below level 2
    def rec(i):
        y, q, f = V[i]["val"], V[i]["q"], V[i]["f"]
        if q == -2: return
        for g in range(0, 6 - f + 1):
            num = 2**(g + 1) * y - 1
            if num % 3 == 0:
                j = add(q - 1, f + g, num // 3, i); order_low.append(j); rec(j)
    rec(spine[2])
    return V, spine, sib, order_low
def certificate(z2):
    V, spine, sib, order_low = build(z2)
    R = [v["C"] for v in V]; total = sum(R)
    for q in range(-2, 5):
        if q < 2: us = [j for j in order_low if V[j]["q"] == q]
        else: us = sib[q] + [spine[q]]
        for u in us:
            P = [u]
            while len(P) < 6: P.append(V[P[-1]]["succ"])
            t = min(R[v] for v in P)
            for v in P: R[v] -= t
            total += 3*t
    return total, len(V)
note = [55381827476674, 85508426165851, 159438715820254, 57233309993605, 117485725907422, 119396483759170, 53728918801474, 77945590800082, 253832943124126]
print("D =", D, "(note: 57127475625984)")
for a in range(9):
    z2 = (63*(a + 1) + 80) % 81
    tot, n = certificate(z2)
    # independence of the lift
    tot2, _ = certificate(z2 + 81*12345); tot3, _ = certificate(z2 - 81*7)
    print("a = %d, z2 = %2d mod 81 (x = %d mod 9): %2d vertices, total %15d, note %15d, equal %s, total/D = %.5f, lift-independent %s" % (a, z2, (4*(z2 + 1)//9 - 1) % 9 if (4*(z2+1)) % 9 == 0 else -1, n, tot, note[a], tot == note[a], tot/D, tot == tot2 == tot3))
