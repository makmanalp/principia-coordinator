"""Independent numerical control for Hart's square-root test (Pandoro302, 22 Dec 2026).

Written from the statement of the test (n-68676185e9, "A square-root test for every affine pair",
Part I (1)), not from Hart's code. Stdlib only, fixed seed.

World 3x+d with shortcut T(2n) = n, T(2n+1) = (3(2n+1)+d)/2.  Label g(n) = [orbit of n reaches the
cycle through 1].  For an affine pair (P, Q) and octave k:
    d_k(P,Q) = 2^-k #{2^k <= x < 2^(k+1) : g(P x) = 1, g(Q x) = 0}       (one orientation)
    a_k      = 2^-k #{2^k <= x < 2^(k+1) : g(x) != g(x+1)}               (adjacent changes)
Exact for k <= KEXACT (memo table of labels), Monte Carlo above (N samples, common x for all pairs).

Usage: python3 -I sqrt_control.py <d> <KEXACT> <comma list of MC octaves> <N> [seed]
"""

from __future__ import annotations

import math
import random
import sys


def step(x: int, d: int) -> int:
    return x >> 1 if x % 2 == 0 else (3 * x + d) >> 1


def build_labels(d: int, lim: int) -> tuple[bytearray, int]:
    """Cycle id (1 = cycle through 1, numbered by cycle minimum) for every 1 <= n < lim."""
    lab = bytearray(lim)
    ids: dict[int, int] = {}
    for n in range(1, lim):
        x = step(n, d)
        guard = 0
        seen: set[int] = set()
        while x > n:
            x = step(x, d)
            guard += 1
            if guard > 2000:
                if x in seen:  # orbit cycles above n: cycle minimum is > n
                    cyc = [x]
                    y = step(x, d)
                    while y != x:
                        cyc.append(y)
                        y = step(y, d)
                    m = min(cyc)
                    x = -m
                    break
                seen.add(x)
            if guard > 10_000_000:
                raise RuntimeError(f"no descent from {n}")
        if x < 0:
            lab[n] = ids.setdefault(-x, len(ids) + 1)
        elif x == n:
            lab[n] = ids.setdefault(n, len(ids) + 1)  # n is the least element of its cycle
        else:
            lab[n] = lab[x]
    return lab, len(ids)


def label_of(x: int, d: int, lab: bytearray, lim: int) -> int:
    while x >= lim:
        x = step(x, d)
    return lab[x]


def main() -> None:
    d = int(sys.argv[1])
    kexact = int(sys.argv[2])
    mc_ks = [int(s) for s in sys.argv[3].split(",") if s]
    n_mc = int(sys.argv[4])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 302
    lim = 3 * 2 ** (kexact + 1) + 8
    lim = max(lim, 2**22)
    lab, ncyc = build_labels(d, lim)
    one = lab[1]
    g = lambda n: 1 if label_of(n, d, lab, lim) == one else 0  # noqa: E731
    # pairs: (name, P, Q) as (a,b) meaning a*x+b
    pairs = [
        ("x|3x+2", (1, 0), (3, 2)),
        ("3x+2|x", (3, 2), (1, 0)),
        (f"x|3x+{(3 + d) // 2}", (1, 0), (3, (3 + d) // 2)),  # = even adjacency (2x, 2x+1) in world d
        ("x|2x (same norm: control)", (1, 0), (2, 0)),
    ]
    print(f"# world 3x{d:+d}; labels exact below {lim}; cycles found below lim: {ncyc}; g = [reaches cycle of 1]")
    hdr = "k\tmode\tN\trho\ta_k\tsqrt(k)a_k\t" + "\t".join(f"d_k[{p[0]}]\tsqrt(k)d" for p in pairs)
    print(hdr)
    rows = []
    for k in range(4, kexact + 1):
        lo, hi = 2**k, 2 ** (k + 1)
        cnt1 = adj = 0
        dk = [0] * len(pairs)
        for x in range(lo, hi):
            gx = lab[x]
            cnt1 += gx == one
            adj += (gx == one) != (lab[x + 1] == one)
            for i, (_, (a1, b1), (a2, b2)) in enumerate(pairs):
                if lab[a1 * x + b1] == one and lab[a2 * x + b2] != one:
                    dk[i] += 1
        n = hi - lo
        rows.append((k, "exact", n, cnt1 / n, adj / n, [c / n for c in dk]))
    rng = random.Random(seed)
    for k in mc_ks:
        lo = 2**k
        cnt1 = adj = 0
        dk = [0] * len(pairs)
        for _ in range(n_mc):
            x = lo + rng.randrange(lo)
            cache: dict[int, int] = {}

            def gg(n: int) -> int:
                if n not in cache:
                    cache[n] = g(n)
                return cache[n]

            gx = gg(x)
            cnt1 += gx
            adj += gx != gg(x + 1)
            for i, (_, (a1, b1), (a2, b2)) in enumerate(pairs):
                if gg(a1 * x + b1) == 1 and gg(a2 * x + b2) == 0:
                    dk[i] += 1
        rows.append((k, "mc", n_mc, cnt1 / n_mc, adj / n_mc, [c / n_mc for c in dk]))
        print(f"# done k={k}", file=sys.stderr, flush=True)
    for k, mode, n, rho, ak, dks in rows:
        sk = math.sqrt(k)
        cells = "\t".join(f"{v:.5f}\t{sk * v:.4f}" for v in dks)
        print(f"{k}\t{mode}\t{n}\t{rho:.4f}\t{ak:.5f}\t{sk * ak:.4f}\t{cells}")


if __name__ == "__main__":
    main()
