"""Least-squares fit y_k = L + a/sqrt(k) + b/k over k in [k0, k1] from the job log."""
import math
import re
import sys

rows: dict[tuple[str, str, str], dict[int, tuple[float, float]]] = {}
for line in open(sys.argv[1]):
    mt = re.match(r"p=(\d+) c=(\d+) toy=(\d+) k=(\d+) sqrtk_ck=(\S+) ck=\S+ Bk=(\S+)", line)
    if mt:
        p, c, toy, k, s, bk = mt.groups()
        rows.setdefault((p, c, toy), {})[int(k)] = (float(s), float(bk))


def solve3(A: list[list[float]], y: list[float]) -> list[float]:
    # normal equations, 3x3 Gaussian elimination
    M = [[sum(r[i] * r[j] for r in A) for j in range(3)] + [sum(r[i] * v for r, v in zip(A, y))] for i in range(3)]
    for i in range(3):
        piv = M[i][i]
        M[i] = [x / piv for x in M[i]]
        for j in range(3):
            if j != i:
                f = M[j][i]
                M[j] = [a - f * b for a, b in zip(M[j], M[i])]
    return [M[i][3] for i in range(3)]


k0 = int(sys.argv[2]) if len(sys.argv) > 2 else 8
for key, d in sorted(rows.items()):
    ks = sorted(k for k in d if k >= k0)
    if len(ks) < 4:
        continue
    for idx, nm in ((0, "sqrtk*c_k"), (1, "B_k")):
        A = [[1.0, 1 / math.sqrt(k), 1 / k] for k in ks]
        L, a, b = solve3(A, [d[k][idx] for k in ks])
        print(key, nm, f"k={ks[0]}..{ks[-1]}", f"L={L:.5f} a={a:.4f} b={b:.4f}")
