"""Parity-word statistics of the Antihydra orbit (seed 8 under H(h) = floor(3h/2)).

Reference (slow) engine: h += h >> 1, one step at a time.
Fast engine (the one actually run for large T): blocks of k steps, using the shift law
    H^k(lo + 2^k hi) = H^k(lo) + 3^k hi        (lo = h mod 2^k),
so the k parities come from the small integer lo and the big integer is touched once per
block.  The two engines are compared bit for bit on the first CHECK steps.
Stdlib only.  Usage: python3 -I orbit_stats.py LOG2_T [seed] [outfile-for-bits]
"""
from __future__ import annotations

import math
import sys
import time


def slow_bits(seed: int, T: int) -> bytearray:
    out = bytearray(T)
    h = seed
    for t in range(T):
        out[t] = h & 1
        h += h >> 1
    return out


def fast_bits(seed: int, T: int, k: int = 4096) -> bytearray:
    out = bytearray(T)
    h = seed
    mask = (1 << k) - 1
    p3 = 3**k
    t = 0
    while t < T:
        kk = min(k, T - t)
        if kk != k:
            mask = (1 << kk) - 1
            p3 = 3**kk
        lo = h & mask
        hi = h >> kk
        for i in range(t, t + kk):
            out[i] = lo & 1
            lo += lo >> 1
        h = lo + p3 * hi
        t += kk
    return out


def main() -> None:
    lg = int(sys.argv[1])
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    T = 1 << lg
    t0 = time.time()
    CHECK = min(T, 30000)
    assert fast_bits(seed, CHECK, 512) == slow_bits(seed, CHECK), "engines disagree"
    bits = fast_bits(seed, T)
    print(f"seed {seed}, T = 2^{lg} = {T} terms, fast engine (checked vs reference on {CHECK} terms), {time.time()-t0:.1f}s")
    if len(sys.argv) > 3:
        with open(sys.argv[3], "wb") as f:
            f.write(bytes(bits))

    # walk: E_t = #even among first t; counter c_t = 3E_t - t (Antihydra halts iff c_t < 0 some t)
    E = 0
    cmin_ratio = (10.0, 0)
    maxdev = 0.0
    maxdev_t = 0
    cp = {1 << j for j in range(4, lg + 1)}
    rows = []
    c = 0
    cmin_after = None
    for t in range(1, T + 1):
        if bits[t - 1] == 0:
            E += 1
        d = 2 * E - t
        if abs(d) > maxdev:
            maxdev, maxdev_t = abs(d), t
        if t >= 64:
            ratio = (3 * E - t) / t
            if ratio < cmin_ratio[0]:
                cmin_ratio = (ratio, t)
        if t in cp:
            rows.append((t, E, d / math.sqrt(t), 3 * E - t))
    print("  t, E_t, z = (2E_t - t)/sqrt(t), counter 3E_t - t")
    for row in rows:
        print(f"  2^{int(math.log2(row[0])):>2}  {row[1]:>9}  {row[2]:+.3f}  {row[3]}")
    print(f"  max_t |2E_t - t| = {int(maxdev)} at t = {maxdev_t}; / sqrt(T) = {maxdev/math.sqrt(T):.3f} "
          f"(fair coin: median of max|S_t|/sqrt(T) about 1.15, 5%..95% about 0.56..2.24)")
    print(f"  min over t >= 64 of counter/t = {cmin_ratio[0]:.4f} at t = {cmin_ratio[1]} (halting needs it below 0; fair coin tends to 0.5)")

    # runs of odd terms / even terms
    def runs(val: int) -> dict[int, int]:
        hist: dict[int, int] = {}
        cur = 0
        for b in bits:
            if b == val:
                cur += 1
            elif cur:
                hist[cur] = hist.get(cur, 0) + 1
                cur = 0
        return hist
    for val, name in ((1, "odd"), (0, "even")):
        hist = runs(val)
        n = sum(hist.values())
        mean = sum(L * m for L, m in hist.items()) / n
        chi = 0.0
        tail_obs = n
        dof = 0
        for L in range(1, 15):
            exp = n / 2**L
            chi += (hist.get(L, 0) - exp) ** 2 / exp
            tail_obs -= hist.get(L, 0)
            dof += 1
        exp_tail = n / 2**14
        chi += (tail_obs - exp_tail) ** 2 / exp_tail
        print(f"  {name} runs: {n} runs, mean length {mean:.5f} (fair: 2), longest {max(hist)}, "
              f"chi2 vs geometric = {chi:.1f} on {dof} dof")

    # non-overlapping k-blocks
    for k in (1, 2, 3, 4, 6, 8, 10, 12):
        cnt = [0] * (1 << k)
        nb = T // k
        for i in range(nb):
            v = 0
            base = i * k
            for j in range(k):
                v = (v << 1) | bits[base + j]
            cnt[v] += 1
        exp = nb / (1 << k)
        chi = sum((x - exp) ** 2 / exp for x in cnt)
        dof = (1 << k) - 1
        z = (chi - dof) / math.sqrt(2 * dof)
        print(f"  blocks k={k:>2}: chi2 = {chi:.1f} on {dof} dof, z = {z:+.2f}, min/max count ratio to expected = {min(cnt)/exp:.3f}/{max(cnt)/exp:.3f}")

    # autocorrelation of +-1 word
    worst = (0.0, 0)
    for lag in range(1, 41):
        s = 0
        for i in range(T - lag):
            s += 1 if bits[i] == bits[i + lag] else -1
        z = s / math.sqrt(T - lag)
        if abs(z) > abs(worst[0]):
            worst = (z, lag)
    print(f"  autocorrelation lags 1..40: largest |z| = {worst[0]:+.2f} at lag {worst[1]} (40 tests; |z| > 3.0 would be notable)")
    print(f"  total {time.time()-t0:.1f}s")


if __name__ == "__main__":
    main()
