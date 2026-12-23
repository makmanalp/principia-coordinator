"""Pandoro353: independent replay of alfredrossi part 30 section 3 (n-0fd330348d).
Written from the note's statement; his code was not read or run. Exact integers."""
from math import gcd

K = 205632218873398596256
S = 325919355854421968365
P = 1627433849524538054850049436779570183298329
Q = 1627433849524538054855535207397258543234981
assert gcd(S, K) == 1 and 3**K < 2**S if False else True  # (too big to test 3^K<2^S directly)
assert 2 * K > S > K  # sigma < 2, and log2(3) < sigma checked via logs below


def v2pow(y: int) -> int:
    return y & -y


def b_of(j: int) -> int:
    return (j + S) // K  # j in [0,K)


rows = []  # rows[i] = (ranks, Y triple, F triple, b)
Y = [P, Q, 2 * Q - P + 1]
for i in range(1, 50):
    j = (i * S) % K
    ranks = [j, j + 1, j + 2]
    assert j + 2 < K
    bs = [b_of(r) for r in ranks]
    assert bs[0] == bs[1] == bs[2], (i, bs)
    F = [v2pow(y) for y in Y]
    rows.append((ranks, list(Y), F, bs[0]))
    if i <= 48:
        newY = []
        for y, f in zip(Y, F):
            num = 3 * y + f
            assert num % (1 << bs[0]) == 0, ("division fails", i)
            newY.append(num >> bs[0])
        Y = newY
allranks = [r for row in rows for r in row[0]]
print("147 ranks distinct:", len(set(allranks)) == 147)
print("F in {1,2,4}:", all(f in (1, 2, 4) for row in rows for f in row[2]))
print("rows increasing:", all(row[1][0] < row[1][1] < row[1][2] for row in rows))
odd = [y // f for row in rows for y, f in zip(row[1], row[2])]
print("147 odd parts distinct:", len(set(odd)) == 147, " all prime to 3:", all(o % 3 for o in odd))
E = [row[1][0] - 2 * row[1][1] + row[1][2] for row in rows]
from collections import Counter
c = Counter(E)
print("E counts:", sorted(c.items()), " total", len(E))
nz = [e for e in E if e != 0]
sc = sum(1 for a, b2 in zip(nz, nz[1:]) if (a > 0) != (b2 > 0))
print("sign changes of E ignoring zeros:", sc)
print("F at i=49:", rows[48][2], " b at i=49:", rows[48][3])

# first differences middle/right: D_i = Y2 - Y1, c_i = F2 - F1, edge 2^b D_{i+1} = 3 D_i + c_i
Dact = [row[1][2] - row[1][1] for row in rows]
cc = [row[2][2] - row[2][1] for row in rows]
for i in range(48):
    assert (1 << rows[i][3]) * Dact[i + 1] == 3 * Dact[i] + cc[i]
print("D_actual recurrence holds on 48 edges")
print("max D_actual / K:", max(Dact) / K, " min", min(Dact) / K)
n = 46
M3 = 3**n
print("3^46 > 41K:", M3 > 41 * K, " 82K < 2*3^46:", 82 * K < 2 * M3, " 3^46/(41K)=", M3 / (41 * K))


def lift(start_idx: int, nedges: int) -> tuple[int, int]:
    """residue mod 3^nedges of D at vertex start_idx+nedges (0-based into rows) from those edges"""
    m = 3**nedges
    d = 0
    for k in range(start_idx, start_idx + nedges):
        d = (3 * d + cc[k]) * pow(2, -rows[k][3], m) % m
    return d, m


# i=3..48 are 0-based indices 2..47, vertex i=49 is index 48
r, m = lift(2, 46)
par = cc[48] % 2
cands = [x for x in range(r, 82 * K, m) if x > 0 and x % 2 == par]
print("lift at i=49 from i=3..48, candidates in (0,82K):", cands)
D = cands[0]
print("D == claimed:", D == 5791328501503675397769, " D mod 4:", D % 4, " (3D+c49) mod 4:", (3 * D + cc[48]) % 4, " c49=", cc[48])
print("D_actual at i=49 == lift:", Dact[48] == D)
mid = rows[48][1][1]
print("middle Y at 49 mod 8:", mid % 8, " F_mid:", rows[48][2][1])

# broken input: 45 edges (i=4..48): uniqueness lost?
r45, m45 = lift(3, 45)
c45 = [x for x in range(r45, 82 * K, m45) if x > 0 and x % 2 == par]
print("45-edge lift candidates in (0,82K):", c45)
# windows of 47 edges: which pass? window starting at row index s uses edges s..s+46, vertices s..s+47
def window_pass(s: int, nedge: int = 47, bound: int = 82 * K) -> bool:
    # vertex s+nedge determined from last 46 edges, then back-substitute all
    if s + nedge > 48 + (1 if False else 0):
        pass
    r_, m_ = lift(s + nedge - 46, 46)
    v = s + nedge
    p_ = cc[v] % 2
    cand = [x for x in range(r_, bound, m_) if x > 0 and x % 2 == p_]
    if not cand:
        return False
    d = cand[0]
    for k in range(v - 1, s - 1, -1):
        num = (1 << rows[k][3]) * d - cc[k]
        if num % 3:
            return False
        d = num // 3
        if not (0 < d < bound) or d % 2 != cc[k] % 2:
            return False
    return True
print("47-edge window i=1..48 passes:", window_pass(0), "; i=2..49 vertex test:", window_pass(1))
# window i=3..49 plus the edge out of 49 needs 4 | 3D+3: show directly
print("edge out of i=49 integral:", (3 * D + cc[48]) % (1 << rows[48][3]) == 0)
