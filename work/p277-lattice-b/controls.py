"""Controls (docs/CONTROLS.md rows 1-3), written from the statements, not from p270 code.
For genuine positive cycles of 3x+c (min prime to c, min < XMAX), c in CLIST:
 (i)  c(w) := D/gcd(D,R_w) equals c exactly (the census quantity sees the world);
 (ii) at the bit coding (A,B)=(0,1), cut at each 0, Delta=-1, N~_0 = N_0/2^{s(P_1)}:
      D | c*N~_0 (Lemma A' world form), and every representative of N~_0 mod D is a multiple
      of D/c, so the least |rep| is >= D/c (the 'small representative' floor).
 (iii) broken input: the same word read with D replaced by D+2 must break (i).
Usage: python3 -I controls.py"""
from math import gcd

XMAX = 3000
CLIST = (5, 7, 11, 13, 37, 233)


def cycles(c: int):
    out, seen = set(), set()
    for x0 in range(1, XMAX):
        x, path = x0, []
        while x not in seen and x < 10**15 and x not in path:
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + c) // 2
        if x in path:
            cyc = path[path.index(x):]
            m = min(cyc)
            if gcd(m, c) == 1:
                w, y = "", m
                while True:
                    w += "1" if y % 2 else "0"
                    y = y // 2 if y % 2 == 0 else (3 * y + c) // 2
                    if y == m:
                        break
                out.add((m, w))
        seen.update(path)
    return sorted(out)


def R(w: str) -> int:
    K = w.count("1")
    t = [i for i, ch in enumerate(w) if ch == "1"]
    return sum(3 ** (K - 1 - i) * 2**ti for i, ti in enumerate(t))


def bit_sums(w: str):
    """For each rotation starting with '0': blocks P_j = 0 1^{n_j}; return N~_0."""
    S = len(w)
    res = []
    for r in range(S):
        u = w[r:] + w[:r]
        if u[0] != "0":
            continue
        blocks, cur = [], ""
        for ch in u:
            if ch == "0" and cur:
                blocks.append(cur)
                cur = ""
            cur += ch
        blocks.append(cur)
        s = [len(p) for p in blocks]
        k = [p.count("1") for p in blocks]
        N = sum(2 ** sum(s[: j + 1]) * 3 ** sum(k[j + 1:]) for j in range(len(blocks)))
        assert N % 2 ** s[0] == 0
        res.append(N // 2 ** s[0])
    return res


ok = bad = 0
for c in CLIST:
    for m, w in cycles(c):
        S, K = len(w), w.count("1")
        D = 2**S - 3**K
        if D <= 0:
            continue
        cw = D // gcd(D, R(w))
        cb = (D + 2) // gcd(D + 2, R(w))
        sums = bit_sums(w)
        lemma = all((c * n) % D == 0 for n in sums)
        floor = min(min(n % D, D - n % D) for n in sums)
        mult = all((n % D) % (D // c) == 0 for n in sums)
        good = cw == c and lemma and mult and floor >= D // c and cb != c
        ok += good
        bad += not good
        if S >= 20 or not good:
            print(f"c={c} min={m} S={S} K={K} D={D} c(w)={cw} cuts={len(sums)} "
                  f"D|c*N~0:{lemma} least|rep|/(D/c)={floor/(D//c):.0f} broken c={cb}")
print(f"cycles checked {ok + bad}, pass {ok}, fail {bad}")
