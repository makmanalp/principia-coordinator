# Check (Sonata) of the conclusion of section 2a of part IV: for m = 3^D v following OOE for N decisions, a start 0 < y < m whose orbit
# first joins the orbit of m at x_j with j inside the prefix must use MORE than k_j + D odd steps (k_j = odd decisions of m before j).
# Also: first entrance is never at j = 0 nor at a date j = 0 mod 3 (after the even decision), and is through 2 x_j.
import sys
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def v3(n):
    d = 0
    while n % 3 == 0: n //= 3; d += 1
    return d
tot = 0; worst = None; badres = 0; notvia = 0
for m in [int(a) for a in sys.argv[1:]]:
    orb = [m]
    while orb[-1] != 1: orb.append(T(orb[-1]))
    idx = {}
    for j, v in enumerate(orb): idx.setdefault(v, j)
    agree = 0; x = m
    while "OOE"[agree % 3] == ("O" if x & 1 else "E"): x = T(x); agree += 1
    k = [0]
    for j in range(len(orb) - 1): k.append(k[-1] + (orb[j] & 1))
    D = v3(m); cases = 0; margin = None
    for y in range(1, m):
        x = y; r = 0; prev = None
        while x not in idx: r += x & 1; prev = x; x = T(x)
        j = idx[x]
        if j <= agree and prev is not None:
            cases += 1; tot += 1
            if j % 3 == 0: badres += 1
            if prev != 2*x: notvia += 1
            mg = r - k[j] - D
            if margin is None or mg < margin[0]: margin = (mg, y, j, r, k[j])
    print("m = %d (D = %d, OOE agreement %d): starts y < m first joining inside the prefix: %d ; least (odd steps of y) - k_j - D = %s" % (m, D, agree, cases, "%d at y = %d, j = %d (r = %d, k_j = %d)" % margin if margin else "none"), flush=True)
print("all: joins at a date j = 0 mod 3: %d ; joins not through 2 x_j: %d" % (badres, notvia))
