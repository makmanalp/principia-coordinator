"""d187 controls (stdlib, exact integers). Worlds T_d(n) = n/2 (n even), (3n+d)/2 (n odd), d in {1,-1,5}.
Bounds fixed in advance: classes for n <= M = 300000; Hankel windows X in {512, 1024}, N = X//32.
For each world: (1) share of each terminal cycle among starts prime to d;
(2) rank of H_X(f), H_ij = f(X+i+j), 0<=i<X, 0<=j<N, f = [orbit enters the cycle of 1], over GF(2) and GF(p), p = 2^61-1;
(3) callers b = 1 mod 9 (prime to d), arms b and 9b-d: share with the two arms in the same class (orbits merge),
    share with different f (defect);
(4) dyadic rescaling: pairs (8*2^v*b, 2^v*(9b-d)) with both entries in [X, 2X+N): count, and count with equal f.
Broken input: world -1 with the label f replaced by the constant 1 must give rank 1 (the test must tell them apart).
"""
import sys
M = 300000
P = (1 << 61) - 1

def classes(d: int, m: int) -> tuple[list[int], dict[int, int]]:
    """cls[n] = least element of the terminal cycle of n (0 if not computed)."""
    cls: dict[int, int] = {}
    out = [0] * (m + 1)
    for s in range(1, m + 1):
        path = []
        n = s
        seen: dict[int, int] = {}
        while n not in cls and n not in seen:
            seen[n] = len(path)
            path.append(n)
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            if n > 10 ** 40:
                raise SystemExit(f"cap hit at start {s} in world {d}")
        c = cls[n] if n in cls else min(path[seen[n]:])
        for x in path:
            cls[x] = c
        out[s] = c
    return out, cls

def rank_mod(rows: list[list[int]], p: int) -> int:
    rows = [r[:] for r in rows]
    rk = 0
    ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], p - 2, p) if p > 2 else 1
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], rows[rk])]
        rk += 1
    return rk

def main() -> None:
    for d in (1, -1, 5):
        out, cls = classes(d, M)
        c1 = out[1]
        def f(n: int) -> int:
            if n <= M:
                return 1 if out[n] == c1 else 0
            x = n
            while x > M:
                x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            return 1 if out[x] == c1 else 0
        def cl(n: int) -> int:
            x = n
            while x > M:
                x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            return out[x]
        starts = [n for n in range(1, M + 1) if n % abs(d) or abs(d) == 1]
        shares: dict[int, int] = {}
        for n in starts:
            shares[out[n]] = shares.get(out[n], 0) + 1
        top = sorted(shares.items(), key=lambda kv: -kv[1])[:6]
        print(f"world d={d}: cycle of 1 has min {c1}; class shares (starts prime to d, n<={M}):",
              ", ".join(f"min {k}: {v / len(starts):.4f}" for k, v in top))
        for X in (512, 1024):
            N = X // 32
            H = [[f(X + i + j) for j in range(N)] for i in range(X)]
            r2, rp = rank_mod(H, 2), rank_mod(H, P)
            ones = sum(map(sum, H))
            print(f"  X={X} N={N}: rank GF(2)={r2}, rank GF(2^61-1)={rp}, eps(J)=|H-J|^2/(XN)={1 - ones / (X * N):.4f}")
            cnt = eq = 0
            for b in range(1, 2 * X + N, 9):
                if abs(d) != 1 and b % abs(d) == 0:
                    continue
                for v in range(0, 12):
                    s1, s2 = 8 * (1 << v) * b, (1 << v) * (9 * b - d)
                    if X <= s1 < 2 * X + N and X <= s2 < 2 * X + N:
                        cnt += 1
                        eq += f(s1) == f(s2)
            print(f"    rescaled caller pairs inside the window: {cnt}, with equal label: {eq}")
        tot = same = defect = 0
        for b in range(1, M + 1, 9):
            if abs(d) != 1 and b % abs(d) == 0:
                continue
            tot += 1
            a2 = 9 * b - d
            same += cl(b) == cl(a2)
            defect += f(b) != f(a2)
        print(f"  callers b=1 mod 9, b<={M}: {tot}; arms in the same class: {same} ({same / tot:.4f}); "
              f"label defects: {defect} ({defect / tot:.4f})")
    X, N = 512, 16
    Hc = [[1] * N for _ in range(X)]
    print("broken input (constant label): rank", rank_mod(Hc, 2), "(must be 1, and differ from the world -1 rank above)")

if __name__ == "__main__":
    main()
