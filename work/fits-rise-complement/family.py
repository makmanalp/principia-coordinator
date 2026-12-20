"""Members of F_s = {Fits N buyers with 3^H w = -1 mod 2^s}: pointwise check that the n-ee51923d36
within-rise test (max cost <= P_N) finds no contact, and the earliest post-rise h for the exact
word test of n-471f653b3d (shortened starts 3^(F-d) u - 1, 21 <= d <= h-1-A), e = 0."""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from factor_check import contacts, T
K = 196609

def member(N: int, s: int, rng: random.Random) -> tuple[int, int]:
    H = 4 * N + 102; M = 3 ** (N + 5)
    wstar = (17 * pow(2, -(H - 2), 243)) % 243
    rho = (-pow(3, -H, 2 ** s)) % 2 ** s if s else 0
    # w = wstar mod 243, w = rho mod 2^s, random lift in [1, M)
    mod = 243 * 2 ** s
    base = (wstar * 2 ** s * pow(2 ** s, -1, 243) + rho * 243 * pow(243, -1, 2 ** s)) % mod
    w = base + mod * rng.randrange((M - base) // mod)
    assert w % 243 == wstar and (3 ** H * w + 1) % 2 ** s == 0 and 1 <= w < M
    k = (2 ** (H - 2) * w - 17) // 243
    assert 17 + 243 * k == 2 ** (H - 2) * w
    return k, w

def earliest_h(N: int, w: int, hmax: int) -> int | None:
    H = 4 * N + 102
    e = (w & -w).bit_length() - 1; F = H + e; u = w >> e
    for h in range(1, hmax + 1):
        x = 3 ** F * u - 1; A = 0
        for _ in range(h):
            A += x % 2; x = T(x)
        for d in range(21, h - A):
            y = 3 ** (F - d) * u - 1
            for _ in range(h): y = T(y)
            if y == x: return h + e   # post-rise clock j = e + h
    return None

if __name__ == "__main__":
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 19)
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    L = (4 * N + 102) // 4
    for s in (0, 6, 12, 18, 24, 30):
        for _ in range(2):
            k, w = member(N, s, rng)
            P, out = contacts(N, k, "max")
            h = earliest_h(N, w, L)
            bound = s * 1.5849625 + 31
            print(f"N={N} s={s} P={P} within-rise contacts={len(out)} earliest j<=L={h} (n-471f653b3d bound: h > {bound:.1f})", flush=True)
