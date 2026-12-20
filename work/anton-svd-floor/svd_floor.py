"""Spectral floor for anton's approximate-Hankel route (Pandoro251, 20 Dec 2026).

Window H[i][j] = f_L(X + i + j), 0 <= i < X, 0 <= j < N, X = 2^k, N = X/32, f_L(x) = 1 iff
the forward orbit of x under T(n) = n/2, (q n + d)/2 never exceeds L (stay bit, same as
work/anton-late-exit/le.py, which reproduced layers.md section 6 digit for digit).

Eckart-Young (Lokam 2009, Lemma 3.5): min over real rank<=r B of ||H - B||_F^2 equals
sum_{i>r} sigma_i(H)^2.  We get sigma_i^2 as the eigenvalues of the exact integer Gram
matrix G = H^T H, built from lag prefix sums: G[j][j+s] = sum_{i<X} a[i+j] a[i+j+s].

Subcommands:
  run --kmin a --kmax b [--worlds ...]   one JSON line per (k, world, cap) to stdout
  selfcheck                              Gram == H^T H, Gram eigs == direct SVD (k=10),
                                         planted periodic Hankel, mutated control
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "anton-late-exit"))
from le import MEMO, WORLDS, Sup  # noqa: E402


def labels(world: str, k: int) -> dict[str, np.ndarray]:
    """Stay labels over addresses x in [X, 2X+N-1) for caps 3X, kX, floor(X^1.5)."""
    q, d = WORLDS[world]
    X = 1 << k
    N = X >> 5
    caps = {"3X": 3 * X, "kX": k * X, "X^1.5": math.isqrt(X**3)}
    sup = Sup(q, d, size=min(MEMO, 8 * X))
    s = np.fromiter((sup(x) for x in range(X, 2 * X + N - 1)), dtype=np.int64)
    return {c: (s <= L).astype(np.int64) for c, L in caps.items()}


def gram(a: np.ndarray, X: int, N: int) -> np.ndarray:
    """G[j][j'] = sum_{i<X} a[i+j] a[i+j'] for 0 <= j, j' < N (exact int64)."""
    G = np.zeros((N, N), dtype=np.int64)
    j = np.arange(N)
    for s in range(N):
        c = a[: len(a) - s] * a[s:]
        P = np.concatenate(([0], np.cumsum(c)))
        jj = j[: N - s]
        v = P[jj + X] - P[jj]
        G[jj, jj + s] = v
        G[jj + s, jj] = v
    return G


def spectrum(G: np.ndarray) -> np.ndarray:
    """sigma_i^2 in decreasing order."""
    ev = np.linalg.eigvalsh(G.astype(np.float64))[::-1]
    return np.clip(ev, 0.0, None)


def tail(ev: np.ndarray, r: int) -> float:
    return float(math.sqrt(max(0.0, float(ev[r:].sum()))))


def width16(a: np.ndarray, X: int, N: int) -> int:
    """Squared error of anton's width-16 approximant (column j -> column j - j%16)."""
    tot = 0
    for j in range(N):
        b = j - j % 16
        tot += int(np.count_nonzero(a[j : j + X] != a[b : b + X]))
    return tot


def row(tag: str, k: int, cap: str, a: np.ndarray) -> dict[str, object]:
    X = 1 << k
    N = X >> 5
    ev = spectrum(gram(a, X, N))
    tot = float(ev.sum())
    cum = np.cumsum(ev)
    eff = int(np.searchsorted(cum, 0.99 * tot) + 1) if tot > 0 else 0
    out: dict[str, object] = {
        "label": tag,
        "k": k,
        "cap": cap,
        "N": N,
        "density": float(a.mean()),
        "fro2": int(sum(int(a[j : j + X].sum()) for j in range(N))),
        "fro2_eigsum": tot,
        "top": [float(math.sqrt(v)) for v in ev[:5]],
        "eff99": eff,
        "w16_err2": width16(a, X, N),
    }
    for name, r in (("N/32", N // 32), ("N/16", N // 16), ("N/8", N // 8)):
        out[f"T[{name}]"] = tail(ev, r)
    return out


def run(kmin: int, kmax: int, worlds: list[str], controls: bool) -> None:
    rng = np.random.default_rng(20261220)
    for k in range(kmin, kmax + 1):
        for w in worlds:
            t0 = time.time()
            labs = labels(w, k)
            for cap, a in labs.items():
                r = row(w, k, cap, a)
                r["sec"] = round(time.time() - t0, 1)
                print(json.dumps(r), flush=True)
                if controls and w == "3x+1":
                    p = float(a.mean())
                    rnd = (rng.random(len(a)) < p).astype(np.int64)
                    shf = rng.permutation(a)
                    for tag, b in (("random", rnd), ("shuffled", shf)):
                        rr = row(tag, k, cap, b)
                        print(json.dumps(rr), flush=True)


def selfcheck() -> None:
    k = 10
    X, N = 1 << k, 1 << (k - 5)
    a = labels("3x+1", k)["3X"]
    H = np.array([a[i : i + N] for i in range(X)], dtype=np.int64)
    G = gram(a, X, N)
    assert np.array_equal(G, H.T @ H), "Gram != H^T H"
    print("Gram == H^T H exactly (3x+1, k=10, L=3X)")
    sv = np.linalg.svd(H.astype(np.float64), compute_uv=False)
    ev = spectrum(G)
    err = float(np.max(np.abs(np.sqrt(ev) - sv)))
    assert err < 1e-8 * sv[0], err
    print(
        f"Gram eigenvalues vs direct SVD: max |sigma diff| = {err:.2e} (sigma_1 = {sv[0]:.3f})"
    )
    # Eckart-Young directly: truncated SVD error equals the tail
    U, S, Vt = np.linalg.svd(H.astype(np.float64), full_matrices=False)
    r = N // 16
    B = (U[:, :r] * S[:r]) @ Vt[:r]
    d = abs(float(np.linalg.norm(H - B)) - tail(ev, r))
    assert d < 1e-8 * sv[0], d
    print(f"||H - SVD_r(H)||_F == T(r) at r={r}: diff {d:.2e}")
    # planted: periodic label of period 8 -> Hankel rank <= 8, tail(8) = 0
    k2 = 12
    X2, N2 = 1 << k2, 1 << (k2 - 5)
    pat = np.array([1, 0, 1, 1, 0, 0, 1, 0], dtype=np.int64)
    per = np.resize(pat, X2 + N2 - 1)
    ev2 = spectrum(gram(per, X2, N2))
    t8 = tail(ev2, 8)
    assert t8 < 1e-4 * math.sqrt(ev2[0]), t8
    print(
        f"planted period-8 label (k=12): rank {int((ev2 > 1e-6 * ev2[0]).sum())}, T(8) = {t8:.2e}"
    )
    # planted + noise: flip 50 addresses; error of the exact periodic matrix is the
    # weighted flip count, an upper bound for T(8)^2
    rng = np.random.default_rng(1)
    noisy = per.copy()
    idx = rng.choice(np.arange(N2, X2), size=50, replace=False)
    noisy[idx] ^= 1
    ub = math.sqrt(50 * N2)
    tn = tail(spectrum(gram(noisy, X2, N2)), 8)
    assert tn <= ub + 1e-6, (tn, ub)
    print(
        f"planted + 50 flips: T(8) = {tn:.2f} <= sqrt(50 N) = {ub:.2f} (planted floor recovered up to noise)"
    )
    # negative control: mutated Gram (lag off by one) must fail the H^T H check
    bad = G.copy()
    bad[0, 1] += 1
    bad[1, 0] += 1
    assert not np.array_equal(bad, H.T @ H)
    gb = np.zeros_like(G)
    jn = np.arange(N)
    for s in range(N):
        c = a[: len(a) - s] * a[s:]
        P = np.concatenate(([0], np.cumsum(c)))
        jj = jn[: N - s]
        v = P[jj + X - 1] - P[jj]  # mutated: window one short
        gb[jj, jj + s] = v
        gb[jj + s, jj] = v
    HtH = H.T @ H
    diff = np.argwhere(gb != HtH)
    assert len(diff) > 0
    i0, j0 = (int(v) for v in diff[0])
    print(
        f"mutated Gram (window X-1): rejected, {len(diff)} of {N * N} entries differ,"
        f" e.g. G[{i0}][{j0}] = {int(gb[i0, j0])} vs H^T H = {int(HtH[i0, j0])}"
    )
    print("selfcheck OK")


def main(argv: list[str]) -> None:
    if argv[:1] == ["selfcheck"]:
        selfcheck()
        return
    if argv[:1] == ["run"]:
        kmin = int(argv[argv.index("--kmin") + 1])
        kmax = int(argv[argv.index("--kmax") + 1])
        worlds = ["3x+1", "3x-1", "3x+5", "5x+1"]
        if "--worlds" in argv:
            worlds = argv[argv.index("--worlds") + 1].split(",")
        run(kmin, kmax, worlds, "--no-controls" not in argv)
        return
    print(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
