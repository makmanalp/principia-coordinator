"""Pandoro293 census: which splits w ~ X Y^n (n >= 2) exist in bit-stuck cycle-range words.
For each cyclic word: kmax (longest 1-run), lmax, m (blocks), and over periodic stretches with MIXED Y
(both letters, period p, stretch length g >= 2p): max n = g//p and max excess e = g - p (= (n-1)|Y| + frac).
Bit-stuck per (D1) of n-01a5160236: both letters have >= 3 distinct cyclic gap lengths.  Stdlib only."""
import math
import random
import sys
from collections import Counter

DELTA = math.log2(3)


def blocks(w: str):
    # rotate so that w starts with 1 and ends with 0
    i = next(j for j in range(len(w)) if w[j] == "1" and w[j - 1] == "0")
    v = w[i:] + w[:i]
    ks, ls, j = [], [], 0
    while j < len(v):
        a = j
        while j < len(v) and v[j] == "1":
            j += 1
        b = j
        while j < len(v) and v[j] == "0":
            j += 1
        ks.append(b - a)
        ls.append(j - b)
    return ks, ls


def bitstuck(ks, ls) -> bool:
    g1 = set(ls) | ({0} if max(ks) >= 2 else set())
    g0 = set(ks) | ({0} if max(ls) >= 2 else set())
    return len(g1) >= 3 and len(g0) >= 3


def mixed_stretch(w: str):
    """max n and max excess g-p over cyclic periodic stretches of period p whose content has both letters."""
    S = len(w)
    ww = w + w
    best_n, best_e = 1, 0
    for p in range(2, S // 2 + 1):
        run = 0
        # matches ww[i] == ww[i+p] over a doubled+ window; stretch length = run + p
        for i in range(2 * S - p):
            if ww[i] == ww[i + p]:
                run += 1
                g = run + p
                if g > S:
                    g = S
                if g >= 2 * p:
                    st = ww[i + 1 - run: i + 1 + p - (run + p - g)] if False else None
                    # content check: the period block ww[i+1-run : i+1-run+p] must contain both letters
                    blk = ww[i + 1 - run: i + 1 - run + p]
                    if "0" in blk and "1" in blk:
                        n = g // p
                        if n > best_n:
                            best_n = n
                        if g - p > best_e:
                            best_e = g - p
            else:
                run = 0
    return best_n, best_e


def necklaces(S: int):
    seen = set()
    for x in range(1, 2**S - 1):
        w = format(x, f"0{S}b")
        r = min(w[i:] + w[:i] for i in range(S))
        if r != w or r in seen:
            continue
        # primitive
        if any(S % p == 0 and w == w[:p] * (S // p) for p in range(1, S)):
            continue
        seen.add(r)
        yield w


def enum(Smax: int):
    print(f"== exhaustive: primitive necklaces, cycle range 2^S > 3^K, S <= {Smax}")
    tot = Counter()
    hist_n = Counter()
    over = []
    for S in range(4, Smax + 1):
        for w in necklaces(S):
            K = w.count("1")
            if not (2**S > 3**K):
                continue
            ks, ls = blocks(w)
            if not bitstuck(ks, ls):
                continue
            tot["stuck"] += 1
            n, e = mixed_stretch(w)
            hist_n[n] += 1
            if n >= 2:
                tot["has_mixed_n2"] += 1
            if e > max(ks):
                tot["excess>kmax"] += 1
            if e * 1.0 > DELTA * max(ks):
                tot["excess>delta*kmax"] += 1
                if len(over) < 3:
                    over.append((w, e, max(ks)))
    print(f"   bit-stuck words {tot['stuck']}; with a mixed split n>=2: {tot['has_mixed_n2']}; "
          f"mixed excess > kmax: {tot['excess>kmax']}; > log2(3)*kmax: {tot['excess>delta*kmax']}")
    print(f"   max mixed n histogram {sorted(hist_n.items())}; examples excess>delta*kmax {over}")


def rand_word(S: int, K: int, m: int, rng):
    def comp(total, parts):
        cuts = sorted(rng.sample(range(1, total), parts - 1))
        return [b - a for a, b in zip([0] + cuts, cuts + [total])]
    ks, ls = comp(K, m), comp(S - K, m)
    return "".join("1" * k + "0" * l for k, l in zip(ks, ls)), ks, ls


def sample(S: int, ms, N: int, seed=293):
    rng = random.Random(seed)
    K = math.floor(S / DELTA)
    while 2**S <= 3**K:
        K -= 1
    print(f"== random tight-band words S={S}, K={K}, exactly m blocks, N={N} each")
    for m in ms:
        c = Counter()
        en = []
        for _ in range(N):
            w, ks, ls = rand_word(S, K, m, rng)
            if not bitstuck(ks, ls):
                c["not_stuck"] += 1
                continue
            n, e = mixed_stretch(w)
            c["n2"] += n >= 2
            en.append((e, max(ks)))
            c["e>kmax"] += e > max(ks)
        mx = max(en) if en else None
        print(f"   m={m}: not stuck {c['not_stuck']}, mixed split n>=2 {c['n2']}, excess>kmax {c['e>kmax']}, "
              f"max (excess,kmax) {mx}, median kmax {sorted(k for _, k in en)[len(en)//2] if en else None}")


if __name__ == "__main__":
    enum(int(sys.argv[1]) if len(sys.argv) > 1 else 16)
    sample(400, [6, 7, 20, 91], 100)
