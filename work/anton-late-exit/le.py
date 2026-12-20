"""Late-exit census for anton's layers.md (Pandoro250, 20 Dec 2026).

Shortcut map T(n) = n/2 (n even), (q n + d)/2 (n odd).  X = 2^k, N = X/32.
Hankel window: entries (n, j), X <= n < 2X, 0 <= j < N, address x = n + j, so address x
carries multiplicity m(x) = #{(n, j): n + j = x} = min(x - X + 1, N, 2X + N - 1 - x).

For a cap L, with mx(x) = max_{0<=t<=k} T^t x and sup(y) = max_{t>=0} T^t y:
  early exit  : mx(x) > L               (first exit at some t <= k; M_t(x) = 1)
  late exit   : mx(x) <= L < sup(T^k x) (survives k steps, P_k(x) = 1, exits later)
  stay        : sup(x) <= L             (b_L(x) = 1)
S_k(L) = sum of m(x) over late exits; E_k(L) likewise for early exits.

Subcommands (stdlib only, exact integers):
  census --world W --kmin a --kmax b    one JSON line per k (caps 3X, kX, floor(X^1.5))
  repro  --world W --k K                width-16, series (3) and four-correction errors
                                        of layers.md (2)-(3) for the stay bit at L = 3X
  selfcheck                             bitset errors vs a direct entry sum (k = 10),
                                        census vs a naive orbit walk, mutated control
"""

from __future__ import annotations

import json
import math
import sys
from array import array

WORLDS: dict[str, tuple[int, int]] = {
    "3x+1": (3, 1),
    "3x-1": (3, -1),
    "3x+5": (3, 5),
    "5x+1": (5, 1),
}
BIG = (
    1 << 44
)  # sup values above this are stored as BIG + 1 (above every cap used, k <= 26)
MEMO = 1 << 25


def step(n: int, q: int, d: int) -> int:
    return (q * n + d) >> 1 if n & 1 else n >> 1


class Sup:
    """sup(y) = max over the forward orbit of y (cycles detected), capped at BIG + 1."""

    def __init__(self, q: int, d: int, size: int = MEMO) -> None:
        self.q, self.d, self.size = q, d, size
        self.memo = array("Q", bytes(8 * size))

    def __call__(self, y: int) -> int:
        q, d, memo, size = self.q, self.d, self.memo, self.size
        path: list[int] = []
        pos: dict[int, int] = {}
        v = y
        cyc = -1
        while True:
            if v < size and memo[v]:
                tail = memo[v]
                break
            if v > BIG:
                tail = BIG + 1
                break
            if v in pos:
                cyc = pos[v]
                tail = max(path[cyc:])
                break
            pos[v] = len(path)
            path.append(v)
            v = (q * v + d) >> 1 if v & 1 else v >> 1
        run = tail
        for i in range(len(path) - 1, -1, -1):
            p = path[i]
            if i < cyc:
                run = max(run, p)
            elif cyc < 0:
                run = max(run, p)
            # i >= cyc >= 0: inside the cycle, value is the cycle max (= tail)
            if p < size:
                memo[p] = run
        return max(run, y) if y <= BIG else BIG + 1


def mult(x: int, X: int, N: int) -> int:
    return min(x - X + 1, N, 2 * X + N - 1 - x)


def caps(k: int) -> dict[str, int]:
    X = 1 << k
    return {"3X": 3 * X, "kX": k * X, "X^1.5": math.isqrt(X**3)}


def census_k(world: str, k: int, sup: Sup) -> dict[str, object]:
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    cs = caps(k)
    names = list(cs)
    Ls = [cs[c] for c in names]
    late = [0] * 3
    early = [0] * 3
    late_n = [0] * 3  # unweighted address counts
    early_n = [0] * 3
    for x in range(X, 2 * X + N - 1):
        v = x
        mx = x
        for _ in range(k):
            v = (q * v + d) >> 1 if v & 1 else v >> 1
            if v > mx:
                mx = v
        s = sup(v)
        w = min(x - X + 1, N, 2 * X + N - 1 - x)
        for i in range(3):
            L = Ls[i]
            if mx > L:
                early[i] += w
                early_n[i] += 1
            elif s > L:
                late[i] += w
                late_n[i] += 1
    XN = X * N
    out: dict[str, object] = {"world": world, "k": k, "X": X, "N": N, "XN": XN}
    for i, c in enumerate(names):
        out[c] = {
            "L": Ls[i],
            "S": late[i],
            "E": early[i],
            "S_ratio": late[i] / XN,
            "E_ratio": early[i] / XN,
            "S_addr": late_n[i],
            "E_addr": early_n[i],
        }
    return out


# ------------------------------------------------------------------ layers (2)-(3)


def window_bits(world: str, k: int, L: int) -> tuple[int, int, list[int], int]:
    """Bitsets over addresses x in [X, 2X+N-1) (bit x - X): f = b_L(x), g = b_L(T^k x),
    A_t = M_t(x) g(x) for t = 1..k (index t), plus the address count."""
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    sup = Sup(q, d, size=min(MEMO, 8 * X))
    F = G = 0
    A = [0] * (k + 1)
    for x in range(X, 2 * X + N - 1):
        b = x - X
        v = x
        first = 0
        for t in range(1, k + 1):
            v = (q * v + d) >> 1 if v & 1 else v >> 1
            if not first and v > L:
                first = t
        gv = sup(v) <= L
        if gv:
            G |= 1 << b
        if first == 0 and gv:
            F |= 1 << b
        if first and gv:
            A[first] |= 1 << b
    return F, G, A, 2 * X + N - 1 - X


def clear(j: int, t: int, w: int) -> int:
    return j - (1 << t) * ((j >> t) % w)


def layer_error(F: int, G: int, A: list[int], X: int, N: int, widths: list[int]) -> int:
    """Squared Frobenius error of H - Z, Z_{n,j} = g(x_0) - sum_t M_t(x_t) g(x_t)
    (stay bit, e = 0); widths[0] = w_0, widths[t] = w_t for t = 1..d."""
    mask = (1 << X) - 1
    cache: dict[tuple[str, int, int], int] = {}

    def col(name: str, bits: int, s: int) -> int:
        key = (name, id(bits), s)
        if key not in cache:
            cache[key] = (bits >> s) & mask
        return cache[key]

    tot = 0
    dd = len(widths) - 1
    for j in range(N):
        B = (F >> j) & mask
        C = col("g", G, clear(j, 0, widths[0]))
        As = [col("a", A[t], clear(j, t, widths[t])) for t in range(1, dd + 1)]
        e = B.bit_count() + C.bit_count() - 2 * (B & C).bit_count()
        for i, a in enumerate(As):
            e += a.bit_count() + 2 * (B & a).bit_count() - 2 * (C & a).bit_count()
            for b2 in As[i + 1 :]:
                e += 2 * (a & b2).bit_count()
        tot += e
    return tot


def width16_error(F: int, X: int, N: int) -> int:
    mask = (1 << X) - 1
    tot = 0
    for j in range(N):
        B = (F >> j) & mask
        C = (F >> (j - j % 16)) & mask
        tot += (B ^ C).bit_count()
    return tot


def series_widths(k: int) -> list[int]:
    d = max(0, k - 13)
    w = [32]
    for t in range(1, d + 1):
        a = 64 * (1 << math.ceil(math.log2(t * (t + 1))))
        b = 256 * (1 << ((k - t - 13) // 2))
        w.append(min(a, b))
    return w


def repro(world: str, k: int) -> dict[str, object]:
    X = 1 << k
    N = X >> 5
    F, G, A, _ = window_bits(world, k, 3 * X)
    sw = series_widths(k)
    return {
        "world": world,
        "k": k,
        "width16": width16_error(F, X, N),
        "series_widths": sw,
        "series": layer_error(F, G, A, X, N, sw),
        "four": layer_error(F, G, A, X, N, [32, 128, 128, 128, 128]),
    }


def direct_error(world: str, k: int, L: int, widths: list[int]) -> int:
    """Entry-by-entry sum, for the self-check."""
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    sup = Sup(q, d, size=8 * X)

    def data(x: int) -> tuple[int, int, int]:
        v = x
        first = 0
        for t in range(1, k + 1):
            v = step(v, q, d)
            if not first and v > L:
                first = t
        g = int(sup(v) <= L)
        f = int(first == 0 and g == 1)
        return f, g, first

    D = {x: data(x) for x in range(X, 2 * X + N - 1)}
    tot = 0
    for n in range(X, 2 * X):
        for j in range(N):
            f = D[n + j][0]
            z = D[n + clear(j, 0, widths[0])][1]
            for t in range(1, len(widths)):
                ft, gt, first = D[n + clear(j, t, widths[t])]
                if first == t:
                    z -= gt
            tot += (f - z) ** 2
    return tot


def naive_sup(y: int, q: int, d: int) -> int:
    seen: set[int] = set()
    m = y
    while y not in seen and y <= BIG:
        seen.add(y)
        m = max(m, y)
        y = step(y, q, d)
    return m if y <= BIG else BIG + 1


def selfcheck() -> None:
    for world, (q, d) in WORLDS.items():
        s = Sup(q, d, size=4096)
        for y in range(1, 3000):
            assert min(s(y), BIG + 1) == naive_sup(y, q, d), (world, y)
    print("sup memo == naive walk, 4 worlds, y < 3000")
    k = 10
    X, N = 1 << k, (1 << k) >> 5
    for world in ("3x+1", "3x-1", "5x+1"):
        F, G, A, _ = window_bits(world, k, 3 * X)
        for ws in ([32, 128, 128, 128, 128], [32, 8, 16]):
            a = layer_error(F, G, A, X, N, ws)
            b = direct_error(world, k, 3 * X, ws)
            assert a == b, (world, ws, a, b)
            print(f"bitset == direct  {world} k=10 widths={ws}: {a}")
    # census vs naive: S at cap 3X, k = 10
    for world, (q, d) in WORLDS.items():
        row = census_k(world, k, Sup(q, d, size=8 * X))
        L = 3 * X
        S = E = 0
        for x in range(X, 2 * X + N - 1):
            orb = [x]
            for _ in range(k):
                orb.append(step(orb[-1], q, d))
            if max(orb) > L:
                E += mult(x, X, N)
            elif naive_sup(orb[-1], q, d) > L:
                S += mult(x, X, N)
        r = row["3X"]
        assert isinstance(r, dict) and r["S"] == S and r["E"] == E, (world, r, S, E)
        print(f"census == naive   {world} k=10 L=3X: S={S} E={E}")
    # negative control: a mutated width (w_0 = 16 instead of 32) must change the error
    F, G, A, _ = window_bits("3x+1", k, 3 * X)
    good = layer_error(F, G, A, X, N, [32, 128, 128, 128, 128])
    bad = layer_error(F, G, A, X, N, [16, 128, 128, 128, 128])
    print(
        f"mutated control: {good} vs {bad} ({'differs, ok' if good != bad else 'SAME?!'})"
    )


def main(argv: list[str]) -> None:
    cmd = argv[0]
    opts = dict(zip(argv[1::2], argv[2::2]))
    if cmd == "selfcheck":
        selfcheck()
    elif cmd == "census":
        world = opts["--world"]
        q, d = WORLDS[world]
        sup = Sup(q, d)
        for k in range(int(opts["--kmin"]), int(opts["--kmax"]) + 1):
            print(json.dumps(census_k(world, k, sup)), flush=True)
    elif cmd == "repro":
        print(json.dumps(repro(opts["--world"], int(opts["--k"]))), flush=True)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
