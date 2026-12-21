"""Reference (stdlib): H_t = 2^-t sum_{x mod 2^t} |1 + J_t(3x+s') - J_t(x)| by brute force,
and the same quantity by the sorted pair chain (g, c) of n-c47fc147c7, exactly (integer masses).

Map: T(2v)=v, T(2v+1)=3v+r (r=2: 3x+1 shortcut; r=1: 3x-1 shortcut).
Pair: x and T(2x+1) = 3x+r, compared over t further steps (J_t counts odd inputs)."""
import sys
from collections import defaultdict


def J(x: int, t: int, r: int) -> int:
    j = 0
    for _ in range(t):
        if x & 1:
            x = 3 * (x >> 1) + r
            j += 1
        else:
            x >>= 1
    return j


def brute(t: int, r: int) -> int:
    """Return sum_x |1 + J_t(3x+r) - J_t(x)| over x in [0, 2^t) (exact integer)."""
    return sum(abs(1 + J(3 * x + r, t, r) - J(x, t, r)) for x in range(1 << t))


def step(g: int, c: int, b: int, r: int) -> tuple[int, int]:
    """Pair z, 3^g z + c (g >= 0); fresh bit b = z mod 2. Map T(2v+1)=3v+r, i.e. odd u -> (3u + (2r-3))/2.
    For r = 2: odd u -> (3u+1)/2; r = 1: odd u -> (3u-1)/2."""
    e = 2 * r - 3  # +1 or -1
    p = (b + c) & 1
    h = g + p - b
    if h >= 0:
        # z' = (3^b z + b e)/2 ; w = 3^g z + c, w' = (3^p w + p e)/2
        # 3^{g+p} z = 3^h (2 z' - b e)
        num = 3**p * c + p * e - 3**h * b * e
        assert num % 2 == 0
        c2 = num // 2
        if h == 0:
            c2 = abs(c2)
        return h, c2
    # g = 0, b = 1, p = 0: w = z + c even, w' = w/2; z = 2w' - c; z' = (3z + e)/2 = 3w' + (e - 3c)/2
    num = e - 3 * c
    assert num % 2 == 0
    return 1, num // 2


def chain(t: int, r: int, g0: int = 1) -> int:
    """sum over the 2^t paths of g_t, exact, starting at (g0, r) [pair x, 3x+r]."""
    st: dict[tuple[int, int], int] = {(g0, r): 1}
    for _ in range(t):
        nx: dict[tuple[int, int], int] = defaultdict(int)
        for (g, c), m in st.items():
            if g == 0 and c == 0:
                nx[(0, 0)] += 2 * m
                continue
            for b in (0, 1):
                nx[step(g, c, b, r)] += m
        st = nx
    return sum(g * m for (g, c), m in st.items())


if __name__ == "__main__":
    tmax = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    for r in (2, 1):
        for t in range(1, tmax + 1):
            bf, ch = brute(t, r), chain(t, r)
            print(f"r={r} t={t:2d} brute={bf} chain={ch} H_t={bf / 2**t:.6f} {'OK' if bf == ch else 'MISMATCH'}")
