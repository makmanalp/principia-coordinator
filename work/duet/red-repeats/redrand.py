"""Duet: random deep reducing chains (backward generation) at large S; minimise ell(w)/(S-1).
Usage: python3 redrand.py SAMPLES SMAX SEED"""
from __future__ import annotations
import random
import sys

sys.path.insert(0, "/tmp/claude-0/s/483879658275/scratchpad/j7")
from redrep import subst, primitive  # noqa: E402


def ell_fast(w: str) -> int:
    # longest repeated circular factor: binary search on L with a set of length-L windows of ww
    n = len(w)
    ww = w + w

    def has(L: int) -> bool:
        seen = set()
        for i in range(n):
            s = ww[i:i + L]
            if s in seen:
                return True
            seen.add(s)
        return False

    lo, hi = 0, n - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if has(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo


def rand_word(rng: random.Random, smax: int) -> tuple[str, list]:
    n = rng.randint(1, 6)
    v = "0" * n + "1" if rng.random() < 0.5 else "1" * n + "0"
    chain = []
    while True:
        c = rng.choice("01")
        A = rng.choice("01")
        mode = rng.random()
        if mode < 0.4:
            a = rng.randint(0, 2); b = a + rng.randint(1, 3)
        elif mode < 0.7:
            a = rng.randint(0, 6); b = a + rng.randint(1, 12)
        else:
            a = rng.randint(0, 3); b = a + rng.randint(5, 60)
        w = subst(v, c, A, a, b)
        if len(w) > smax:
            break
        chain.append((c, A, a, b))
        v = w
    return v, chain


def main() -> None:
    samples, smax, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    best = (9.0, "", None)
    viol = 0
    for _ in range(samples):
        w, chain = rand_word(rng, smax)
        S = len(w)
        if S < 3 or not primitive(w):
            continue
        e = ell_fast(w)
        r = e / (S - 1)
        if 3 * e < S - 1:
            viol += 1
            print("VIOLATION S=%d ell=%d chain=%s w=%s" % (S, e, chain, w[:200]))
        if r < best[0]:
            best = (r, w, chain)
    print("violations:", viol, "min ratio ell/(S-1) = %.4f at S=%d" % (best[0], len(best[1])))
    print("chain:", best[2])
    print("word:", best[1][:300])


if __name__ == "__main__":
    main()
