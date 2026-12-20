"""Is the DP optimum always attained by (one free leading letter) + 4-phase word?"""
from fractions import Fraction as F
import sys
sys.path.insert(0, ".")
from dp import run  # noqa: E402

def word_val(g: F, word: list[tuple[int, F]]) -> F:
    x = F(0)
    for m, c in word:
        x = (m * x + c) / 2
    return x

def ext_best(g: F, r: int, k: int, h: int, lead: bool) -> F | None:
    G0, G1, B0, B1 = (1, g), (3, g), (1, F(-2)), (3, F(-2))
    best = None
    leads = [None, "G0", "G1", "B0", "B1"] if lead else [None]
    for ld in leads:
        rr, kk, hh = r, k, h
        pre = []
        if ld is not None:
            t = {"G0": G0, "G1": G1, "B0": B0, "B1": B1}[ld]
            if t[1] < 0:
                rr -= 1
            else:
                hh -= 1
            if t[0] == 3:
                kk -= 1
            if min(rr, kk, hh) < 0:
                continue
            pre = [t]
        for g1 in range(0, min(hh, kk) + 1):
            b1 = kk - g1
            if b1 > rr:
                continue
            g0, b0 = hh - g1, rr - b1
            w = pre + [B0] * b0 + [G0] * g0 + [G1] * g1 + [B1] * b1
            v = word_val(g, w)
            best = v if best is None or v > best else best
    return best

if __name__ == "__main__":
    gs = [F(s) for s in sys.argv[1].split(",")]
    R, K, H = map(int, sys.argv[2:5])
    for g in gs:
        res = run(g, R, K, H)
        fails = []
        fails2 = []
        for r, k, h, dp, gain in res:
            e = ext_best(g, r, k, h, True)
            if e is None or e != dp:
                fails.append((r, k, h, dp - (e if e is not None else 0)))
                if h >= k + 2:
                    fails2.append((r, k, h))
        print(f"gamma={g}: ext-4phase fails {len(fails)} of {len(res)}; with h>=k+2: {len(fails2)}  first: {fails2[:6]}")
