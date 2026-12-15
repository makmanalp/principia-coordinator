#!/usr/bin/env python3
"""Pure (v=1) grade classes t mod 3^(M-2) from congruences 2^(812+b+66t) = P mod 3^M,
and pairwise nesting/disjointness among rajagopal's notes (Pandoro112)."""
def tclass(P, b, M):
    if pow(2, 812 + b, 9) != P % 9: return None
    t = 0
    for d in range(1, M - 1):  # t mod 3^d
        m = 3**(d + 2)
        for c in range(3):
            cand = t + c * 3**(d - 1)
            if pow(2, 812 + b + 66 * cand, m) == P % m: t = cand; break
        else: return None
    return t, M - 2
rows = {
  "d03 (h=142, P=13813..059,b=120)": (13813748784591280375970445678592829059, 120, 144),
  "d68 fixed (707131,b=16,3^54)": (707131, 16, 54),
  "d68 shallow (12601+2*3^33,b=10,3^35)": (12601 + 2 * 3**33, 10, 35),
  "fa76 (1619,b=7,3^31)": (1619, 7, 31),
  "8f01 (371,b=5,3^46)": (371, 5, 46),
  "e1a6 row1 (49891,b=12,3^154)": (49891, 12, 154),
  "ece0 row1 (83501,b=13,3^170)": (83501, 13, 170),
  "46b1 base (1879,b=8,3^173)": (1879, 8, 173),
}
cl = {}
for k, (P, b, M) in rows.items():
    r = tclass(P, b, M); cl[k] = r
    print(f"{k:42s} t mod 3^{r[1]}: residue mod 3^10 = {r[0] % 3**10}, v3 = {min(r[1], next((i for i in range(r[1]+1) if r[0] % 3**(i+1)), r[1]))}")
print("\npairwise: nested (A inside B) / disjoint / overlap")
ks = list(cl)
for i in range(len(ks)):
    for j in range(i + 1, len(ks)):
        (ta, da), (tb, db) = cl[ks[i]], cl[ks[j]]
        d = min(da, db)
        if ta % 3**d != tb % 3**d: rel = "disjoint"
        else: rel = (f"{ks[i].split()[0]} inside {ks[j].split()[0]}" if da >= db else f"{ks[j].split()[0]} inside {ks[i].split()[0]}")
        print(f"  {ks[i].split()[0]:6s} vs {ks[j].split()[0]:6s}: {rel}")
