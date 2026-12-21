"""Stdlib reference for lab.c: exact T_b/U over ALL n in [2^k, 2^(k+1)), e(n) = f(2n+1) - f(2n)."""
import sys


def T(v: int, r: int) -> int:
    return 3 * (v >> 1) + r if v & 1 else v >> 1


def label(name: str, k: int, lmult: float = 96.0):
    if name == "hit5":
        def f(m: int) -> int:
            while m not in (1, 2, 4, 5):
                m = T(m, 2)
            return int(m == 5)
    elif name == "stay":
        L = int(lmult * 2**k)

        def f(m: int) -> int:
            while m > 4:
                if m > L:
                    return 0
                m = T(m, 2)
            return int(m <= L)
    else:  # m3: 3x-1, reaches 1
        def f(m: int) -> int:
            seen = set()
            while m not in seen:
                if m <= 2:
                    return 1
                seen.add(m)
                m = T(m, 1)
            return 0
    return f


if __name__ == "__main__":
    name, k, bmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    f = label(name, k)
    X = 2**k
    e = [f(2 * n + 1) - f(2 * n) for n in range(X, 2 * X)]
    U = sum(map(abs, e))
    print(f"# ref lab={name} k={k} U={U / X:.6f}")
    for b in range(bmax + 1):
        w = 2**b
        Tb = sum(abs(sum(e[i:i + w])) for i in range(0, X, w))
        print(b, f"{Tb / U:.5f}")
