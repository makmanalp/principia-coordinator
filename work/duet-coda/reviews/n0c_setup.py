"""Coda: scalar checks for alfredrossi n-0c599194f5 §§1-3; writes ibounds.txt (i min max, i=-18..200) and rows.txt (A v)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 150
ln2, ln3 = Dm(2).ln(), Dm(3).ln(); Q = 3 ** 18
X = 9 * 2 ** 80 // 10
lists = {41: ((103768467013, 65470613321), (114208327604, 72057431991), 23, 357, 48, (2 ** 71, 2 ** 75)),
         42: ((1193652440098, 753110839881), (4992586555009, 3149971404836), 189, 5286, 51, (2 ** 75 + 1, X))}
rows = []
for v, ((p, b), (c, d), A0, Alast, nrows, (lo, hi)) in lists.items():
    W = 2 ** v
    assert c * b - p * d == 1, "cb-pd"
    assert Dm(p) / b < ln3 / ln2 < Dm(c) / d
    alpha = b * ln3 - p * ln2; gamma = c * ln2 - d * ln3
    A = [A0]
    while len(A) < nrows: A.append(8559 * A[-1] // 8003)
    # m-range of a row: 8003 m <= 1000 T <= 8559 m
    rng = [(-(-1000 * a * W * Q // 8559), 1000 * a * W * Q // 8003) for a in A]
    cov = rng[0][0] <= lo and rng[-1][1] >= hi and all(rng[k + 1][0] <= rng[k][1] + 1 for k in range(len(rng) - 1))
    U = hi
    r1 = Dm("8.560") * (U * alpha + Dm(b) / 3) / W; r2 = Dm("8.560") * U * gamma / W
    # per-row: W/(T+W) > 8.560-scaled bound for that row's max m
    okrow = all(Dm(W) / (a * W * Q + W) > max(alpha + Dm(b) / (3 * l), gamma) for a, (l, u) in zip(A, rng) if u >= lo and l <= hi)
    print(f"v={v}: A last {A[-1]} (claimed {Alast}), rows {len(A)}, cover {cov}, ratios at U: {float(r1):.4f}, {float(r2):.4f}, per-row log-interval test {okrow}, b+d = {b+d}")
    rows += [(a, v) for a in A]
open("rows.txt", "w").write("".join(f"{a} {v}\n" for a, v in rows))
with open("ibounds.txt", "w") as fh:
    for i in range(-18, 201):
        Ds = [D for D in range(-40, 330) if 8002 * Dm(3) ** i <= 16001 * Dm(2) ** D and 1000 * Dm(2) ** D <= 8560 * Dm(3) ** i]
        fh.write(f"{i} {min(Ds)} {max(Ds)}\n")
        if i in (-18, -1, 0, 18, 23, 53): print(f"I_{i} = [{min(Ds)}, {max(Ds)}]")
# correction product bounds -> [8.002, 8.560]
m = Dm(2) ** 71
for v in (41, 42):
    W = Dm(2) ** v
print("X =", X, "| K >= 72057431991+65470613321?", 65470613321 + 72057431991, "; second b+d =", 753110839881 + 3149971404836)
