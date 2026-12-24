"""Replay of the two published H2 purchases of n-2f42180e67 as orbit statements.

For owner O(v) = 2098 + 2304 v, X(v) = 665 + 729 v.  Claim checked here:
  T^8(O) = X,  T^8(9O-1) = 9X-10,  and the donor D satisfies
  T^n(D) = X(v) and T^n(9D-1) = 9X(v)-10  (lower alignment) or the swapped pair,
for one common n.  T is the shortcut map.  Stdlib only.
"""
from __future__ import annotations


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def O(v: int) -> int:
    return 2098 + 2304 * v


def X(v: int) -> int:
    return 665 + 729 * v


def merge(D: int, v: int, cap: int = 2000) -> tuple[str, int, int, int] | None:
    """First n with (T^n D, T^n(9D-1)) = (X, 9X-10) or swapped; returns (kind, n, q_low, q_up)."""
    a, b = D, 9 * D - 1
    x, y = X(v), 9 * X(v) - 10
    qa = qb = 0
    for n in range(cap + 1):
        if a == x and b == y:
            return ("lower", n, qa, qb)
        if a == y and b == x:
            return ("swapped", n, qa, qb)
        qa += a & 1
        qb += b & 1
        a, b = T(a), T(b)
    return None


def main() -> None:
    for v in range(0, 2000):
        o = O(v)
        a, b = o, 9 * o - 1
        for _ in range(8):
            a, b = T(a), T(b)
        assert a == X(v) and b == 9 * X(v) - 10, v
    print("T^8(O)=X and T^8(9O-1)=9X-10 for v<2000: ok")
    cases = [
        ("unit", 191605861672201, 3**31, 402348287326408498, 1297036692682702848),
        ("2^65", 58251, 3**11, 6508017377074, 19791209299968),
    ]
    for name, v0, vs, d0, ds in cases:
        for k in range(0, 6):
            v, D = v0 + vs * k, d0 + ds * k
            r = merge(D, v)
            u, rem = divmod(D - 2098, 2304)
            print(name, "k", k, "merge", r, "D mod 2304 == 2098:", rem == 0,
                  "u<v:", u < v, "D/O %.6g" % (D / O(v)))


if __name__ == "__main__":
    main()
