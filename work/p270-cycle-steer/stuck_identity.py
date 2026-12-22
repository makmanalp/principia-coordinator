"""Stuck-level identity check (Pandoro270, stdlib only).

For a circular binary word w coded by two blocks A, B (cut at an A-start, w = P_1...P_N,
P_j = A B^{n_j}), check the exact identity
    Delta(A,B) * N_A == D * q,   q = 3^{k_A} (D_B x* - R_B) + Delta(A,B)
with x* = R_w / D_w (Fraction), N_A = sum_j 2^{s(P_1..P_j)} 3^{k(P_{j+1}..P_N)}.
Codings are all those reached by anton's binary return steps from the bits (any orientation),
including the stuck (>= 3 return lengths) states. Also a negative control (mutated N_A).
Usage: python3 -I stuck_identity.py SMAX
"""
from fractions import Fraction
import sys


def blk(u: str) -> tuple[int, int, int]:
    s = k = r = 0
    for c in u:
        if c == "1":
            r = 3 * r + 2**s
            k += 1
        s += 1
    return s, k, r


def dd(u: str) -> int:
    s, k, _ = blk(u)
    return 2**s - 3**k


def delta(x: str, y: str) -> int:
    return blk(x)[2] * dd(y) - blk(y)[2] * dd(x)


def necklaces(n: int):
    # primitive binary necklaces of length n (simple brute force, n small)
    seen = set()
    for m in range(1, 2**n - 1):
        w = format(m, f"0{n}b")
        rots = [w[i:] + w[:i] for i in range(n)]
        c = min(rots)
        if c in seen or len(set(rots)) < n:
            continue
        seen.add(c)
        yield c


def returns(seq: list[str], a: str):
    """seq: circular list of letters (block strings). Return (rotated seq starting at a, lengths)."""
    i0 = seq.index(a)
    rot = seq[i0:] + seq[:i0]
    lens, cur = [], -1
    for x in rot:
        if x == a:
            if cur >= 0:
                lens.append(cur)
            cur = 0
        else:
            cur += 1
    lens.append(cur)
    return rot, lens


def codings(w: str):
    """Yield (A, B, rotated letter sequence starting at A) for every reachable two-block state."""
    start = list(w)
    stack = [tuple(start)]
    seen = set()
    while stack:
        seq = list(stack.pop())
        letters = sorted(set(seq))
        if len(letters) != 2:
            continue
        key = (tuple(letters), tuple(seq))
        if key in seen:
            continue
        seen.add(key)
        for a in letters:
            b = letters[0] if a == letters[1] else letters[1]
            rot, lens = returns(seq, a)
            yield a, b, rot, lens
            if seq.count(a) == 1 or seq.count(b) == 1:
                continue
            dist = sorted(set(lens))
            if len(dist) == 2:
                new = []
                j = 0
                for n in lens:
                    new.append(a + b * n)
                stack.append(tuple(new))


def check(w: str):
    s, k, r = blk(w)
    d = 2**s - 3**k
    fails = ctrl_fail = tot = 0
    stuck = 0
    for a, b, rot, lens in codings(w):
        word = "".join(rot)
        sw, kw, rw = blk(word)
        dw = 2**sw - 3**kw
        assert dw == d
        xs = Fraction(rw, dw)
        blocks = [a + b * n for n in lens]
        pre_s = 0
        na = 0
        nctrl = 0
        ks = [blk(p)[1] for p in blocks]
        ss = [blk(p)[0] for p in blocks]
        for j in range(len(blocks)):
            pre_s += ss[j]
            suf_k = sum(ks[j + 1 :])
            na += 2**pre_s * 3**suf_k
            nctrl += 3**pre_s * 2**suf_k if False else 2**(pre_s - ss[j]) * 3**suf_k
        sa, ka, ra = blk(a)
        sb, kb, rb = blk(b)
        db = 2**sb - 3**kb
        dl = delta(a, b)
        q = 3**ka * (db * xs - rb) + dl
        tot += 1
        if len(set(lens)) >= 3:
            stuck += 1
        if Fraction(dl * na) != d * q:
            fails += 1
        if Fraction(dl * nctrl) == d * q:
            ctrl_fail += 1
    return tot, fails, ctrl_fail, stuck


if __name__ == "__main__":
    smax = int(sys.argv[1])
    T = F = C = St = 0
    for n in range(2, smax + 1):
        for w in necklaces(n):
            t, f, c, st = check(w)
            T += t; F += f; C += c; St += st
    print(f"S<= {smax}: codings checked {T} (stuck states {St}); identity failures {F}; "
          f"mutated-N_A passes {C}")
