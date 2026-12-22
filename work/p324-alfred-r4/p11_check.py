"""Independent check of n-6867dcea10 (part 11) tables (Pandoro324). Written from the statement.
Lists: 7 positive gaps, sum D, R_w = sum_{j=0}^{6} 3^(6-j) 2^(s_j) in the given closed interval."""
from itertools import combinations
INT = {11: (2899, 11369), 12: (2963, 15529)}

def comps(D):
    for cuts in combinations(range(1, D), 6):
        c = (0,) + cuts + (D,)
        yield tuple(c[k + 1] - c[k] for k in range(7))

def Rof(w):
    s, R = 0, 0
    for j in range(7):
        R += 3**(6 - j) * 2**s
        s += w[j]
    return R

def col(z):
    """seven odd-to-odd steps from odd z: (gap list, output)."""
    g = []
    for _ in range(7):
        y = 3 * z + 1; v = (y & -y).bit_length() - 1; z = y >> v; g.append(v)
    return tuple(g), z

lists = {}
for D, (lo, hi) in INT.items():
    Ls = {w: Rof(w) for w in comps(D) if lo <= Rof(w) <= hi}
    lists[D] = Ls
    Rs = sorted(Ls.values())
    print(f"D={D}: lists {len(Ls)}; interval span {hi-lo} vs 2(2187+2^D)={2*(2187+2**D)}; "
          f"min R in set {Rs[0]} max {Rs[-1]} (endpoints attained: {Rs[0]==lo}, {Rs[-1]==hi})")
    # residue <-> list check: every list is realised by exactly one odd residue mod 2^(D+1)
    seen = {}
    for x in range(1, 2**(D + 1), 2):
        g, out = col(x)
        if sum(g) == D and g in Ls:
            assert 2**D * out - 2187 * x == Ls[g]
            seen.setdefault(g, []).append(x)
    print(f"   realised by residues: {len(seen)}, all unique: {all(len(v)==1 for v in seen.values())}")

# section 2, arithmetic table: integral d' = (2187 d + (Rv-Rw)/2)/2^D over ordered pairs of lists
print("\nSection 2 arithmetic quotients (pairs of lists, no trajectory constraint):")
for D in (11, 12):
    Rs = sorted(set(lists[D].values()))
    for d in range(0, 6):
        outs = sorted({(2187 * d + (rv - rw) // 2) // 2**D for rv in Rs for rw in Rs
                       if (2187 * d + (rv - rw) // 2) % 2**D == 0})
        print(f"  D={D} d={d}: {outs}")
# trajectory-consistent: inputs z (list w) and z+2d (list v), both permitted, mod 2^(D+1) complete
print("\nSection 2 trajectory-consistent (v at z+2d, w at z, z odd mod 2^(D+1)):")
for D in (11, 12):
    M = 2**(D + 1)
    for d in range(1, 6):
        res = {}
        for z in range(1, M, 2):
            gw, ow = col(z); gv, ov = col(z + 2 * d)
            if gw in lists[D] and gv in lists[D] and ov != ow:
                dp = (ov - ow) // 2
                res.setdefault(dp, set()).add((''.join(map(str, gv)), ''.join(map(str, gw))))
        big = {k: sorted(v) for k, v in res.items() if k > 3}
        print(f"  D={D} d={d}: d' values {sorted(res)}" + (f"  d'>3 pairs: {big}" if big and d <= 3 else ""))
    # reversal: d>0, d'<0
    rev = []
    for d in range(1, 8):
        for z in range(1, M, 2):
            gw, ow = col(z); gv, ov = col(z + 2 * d)
            if gw in lists[D] and gv in lists[D] and ov < ow:
                rev.append((d, (ov - ow) // 2))
    print(f"  D={D} reversals (d,d') found: {sorted(set(rev))}")

# section 3 triples
print("\nSection 3 triples x, x+a, x+6 (a in 2,4), distinct outputs:")
for D in (11, 12):
    M = 2**(D + 1)
    rows, coinc = [], 0
    for x in range(1, M, 2):
        for a in (2, 4):
            cols = [col(x + o) for o in (0, a, 6)]
            if all(g in lists[D] for g, _ in cols):
                outs = [o for _, o in cols]
                if len(set(outs)) == 3: rows.append((x, a, outs, max(outs) - min(outs)))
                else: coinc += 1
    print(f"  D={D}: survivors {rows}  (coincident-output rows discarded: {coinc})")

# section 5 witness pair
z1, z2 = 1134902440597043531429, 1134902440597043531431
print("\nSection 5 pair:")
for _ in range(6):
    g1, o1 = col(z1); g2, o2 = col(z2)
    print("  ", ''.join(map(str, g1)), ''.join(map(str, g2)), sum(g1), sum(g2), (o1 - o2) // 2)
    z1, z2 = o1, o2
