"""Pandoro298: scaled proxy of the open block estimate (own code, stdlib).

At feasible k the real parameters are vacuous (R=k^100 > H=2^{k^{1/4}} until k ~ 2^50), so we scale:
sample n in [2^k, 2^{k+1}), arm B = 3n+2, v = first visit of B below Hp, r = first visit <= Rp from v,
then blocks of length b from r until the first visit to [1,15] or the cap N (steps).
F_j = W_j^2 - theta (anton: b=64, theta=128). Survival forces W >= b/5 on average, so the
completing-the-square box needs b < theta < b^2/25 (b > 25); mode b16 is the mis-scaled first try. Optional selection: anton's sign guard s*d_i>0 for k/2<=i<sigma,
s*d_sigma > k^{1/3} (date window and u != v omitted in the proxy).
Map: T(2x)=x, T(2x+1)=(3(2x+1)+a)/2, a in {1 (Collatz), -1, 5} (controls with cycles avoiding [1,15]).
Prints per-input means of m (complete blocks), sum F, capped fraction Z, and mean F by block index.
"""

import random
import sys
from collections import Counter


def T(x: int, a: int) -> int:
    return x >> 1 if not x & 1 else (3 * x + a) >> 1


def first_below(x: int, bound: int, a: int, limit: int) -> tuple[int, int, list[int]]:
    """first t with x_t < bound (strict); returns (t, value, parity list)."""
    par = []
    t = 0
    while x >= bound and t < limit:
        par.append(x & 1)
        x = T(x, a)
        t += 1
    return t, x, par


def run(a: int, k: int, hp: int, rp: int, b: int, caps: list[int], nsamp: int, select: bool, seed: int = 1, theta: int = 0) -> None:
    theta = theta or 2 * b
    rng = random.Random(seed)
    Hp, Rp = 2**hp, 2**rp
    stats = {N: Counter() for N in caps}
    byblock: dict[int, list[float]] = {}
    lands = Counter()
    kept = 0
    for _ in range(nsamp):
        n = rng.randrange(2**k, 2 ** (k + 1))
        tb, v, pb = first_below(3 * n + 2, Hp, a, 50 * k)
        if v >= Hp:
            continue
        if select:
            ta, u, pa = first_below(n, Hp, a, 50 * k)
            if u >= Hp:
                continue
            sig = min(ta, tb)
            ja = jb = 0
            d = []
            for i in range(sig + 1):
                d.append(1 + jb - ja)
                if i < sig:
                    jb += pb[i]
                    ja += pa[i]
            lo = (k + 1) // 2
            ok = False
            for s in (1, -1):
                if all(s * d[i] > 0 for i in range(lo, sig)) and s * d[sig] > k ** (1 / 3):
                    ok = True
            if not ok:
                continue
        kept += 1
        # restart: first visit <= Rp from v
        r, t = v, 0
        while r > Rp and t < 100 * hp:
            r = T(r, a)
            t += 1
        lands[r] += 1
        Nmax = max(caps)
        x, step, blocks = r, 0, []
        W, full = 0, True
        par_hit = None
        while step < Nmax:
            if 1 <= x <= 15:
                par_hit = step
                break
            W += 1 if x & 1 else -1
            x = T(x, a)
            step += 1
            if step % b == 0:
                blocks.append(W)
                W = 0
        stop = par_hit if par_hit is not None else Nmax
        for N in caps:
            m = min(stop, N) // b
            Fs = sum(w * w - theta for w in blocks[:m])
            st = stats[N]
            st["m"] += m
            st["F"] += Fs
            st["Fpos"] += max(Fs, 0)
            st["Z"] += 1 if (par_hit is None or par_hit > N) else 0
        for j, w in enumerate(blocks[: stop // b]):
            byblock.setdefault(j, []).append(w * w - theta)
    print(f"a={a:+d} k={k} Hp=2^{hp} Rp=2^{rp} b={b} theta={theta} select={select}: kept {kept}/{nsamp}; distinct landings {len(lands)}; max mult {max(lands.values()) if lands else 0}")
    for N in caps:
        st = stats[N]
        print(f"   cap N={N:5d}: mean m={st['m']/kept:7.3f}  mean sumF={st['F']/kept:9.2f}  mean (sumF)+={st['Fpos']/kept:8.2f}  Z frac={st['Z']/kept:.4f}")
    rows = []
    for j in sorted(byblock):
        if j in (0, 1, 2, 4, 8, 16, 32, 64, 128) and byblock[j]:
            L = byblock[j]
            rows.append(f"j={j}:{sum(L)/len(L):+.1f}(n={len(L)})")
    print("   mean F_j among complete blocks: " + "  ".join(rows))


if __name__ == "__main__":
    nsamp = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    mode = sys.argv[2] if len(sys.argv) > 2 else "b64"
    if mode == "b16":  # first (mis-scaled) proxy, kept as a record: theta=2b > b^2/25
        for a in (1, -1, 5):
            run(a, k=160, hp=80, rp=24, b=16, caps=[256, 1024, 4096], nsamp=nsamp, select=False)
    else:
        for a in (1, -1, 5):
            run(a, k=256, hp=128, rp=64, b=64, caps=[512, 2048, 8192], nsamp=nsamp, select=False)
        for a in (1, -1):
            run(a, k=256, hp=128, rp=64, b=64, caps=[512, 2048, 8192], nsamp=nsamp * 4, select=True)
        for a in (1, -1):
            run(a, k=256, hp=128, rp=64, b=32, theta=36, caps=[512, 2048, 8192], nsamp=nsamp, select=False)
        run(1, k=128, hp=64, rp=40, b=64, caps=[512, 2048], nsamp=nsamp * 3, select=False)
