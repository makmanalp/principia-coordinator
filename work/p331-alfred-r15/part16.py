"""Pandoro331: replay of alfredrossi part 16 (n-1c98a170a5) sections 2-3, written from the statement.

enum MAXCH : histories h[-48..-1] in {0,1,2} with <= MAXCH level changes, strict order under the clock
             A_j = floor((r+jS)/K) for the 49 representatives r; state Y_0 = sum 3^{-1-j} 2^{A_j} 2^{2-h_j} mod 3^48;
             forward test on U (both carries allowed): u != 0, p = 2-part(u) <= 4 at j=0 else <= 8,
             2^{b_j} | 3u+p (base clock b_j = a_{j+1}-a_j), for j = 0..88.  Prints history counts per #changes
             and the survivors after each step.  (Own enumeration: DFS over levels, not change locations.)
sec3       : the 2*5^8 paired histories at r=0, bound p <= 4, 43 steps.
ctrl S K L NF : world 3x+d, d=2^S-3^K, every three-level cycle word: the residue from L preceding levels mod 3^L
             must equal the true Y_i (Y = 2^{2-h} x), and the forward test (with d*p) must pass NF steps.
"""

import sys
from collections import Counter
from itertools import product

S, K = 114208327604, 72057431991
M = 3**48


def fl(n: int, k: int) -> int:
    return n // k


def forward(u: int, nsteps: int, bclk: list[int], cap0: int, cap: int, d: int = 1) -> int:
    """Return number of completed steps (nsteps if all pass)."""
    for j in range(nsteps):
        if u == 0:
            return j
        pw = u & -u
        if pw > (cap0 if j == 0 else cap):
            return j
        v = 3 * u + d * pw
        if v % (1 << bclk[j]):
            return j
        u = v >> bclk[j]
    return nsteps


def enum(maxch: int) -> None:
    reps = sorted({0} | {k * S % K for k in range(1, 49)})
    bfut = [fl((j + 1) * S, K) - fl(j * S, K) for j in range(89)]
    inv2 = pow(2, -1, M)
    hist: Counter[int] = Counter()
    done: Counter[int] = Counter()
    best = (0, 0)
    for r in reps:
        A = {j: fl(r + j * S, K) for j in range(-48, 1)}
        w = {j: pow(3, -1 - j, M) * pow(inv2, -A[j], M) % M if A[j] < 0 else 0 for j in range(-48, 0)}
        assert all(A[j] < 0 for j in range(-48, 0))
        # DFS from j=-48 upward
        stack = [(-48, h, 0, w[-48] * (4 >> h) % M) for h in range(3)]
        while stack:
            j, h, ch, acc = stack.pop()
            if j == -1:
                hist[ch] += 1
                n = forward(acc, 89, bfut, 4, 8)
                done[n] += 1
                if n > best[0]:
                    best = (n, acc)
                continue
            bj = A[j + 1] - A[j]
            for h2 in range(3):
                if h2 - h >= bj:
                    continue
                c2 = ch + (h2 != h)
                if c2 > maxch:
                    continue
                stack.append((j + 1, h2, c2, (acc + w[j + 1] * (4 >> h2)) % M))
    print("histories by #changes:", dict(sorted(hist.items())), "total", sum(hist.values()))
    tot = sum(done.values())
    rem = {s: tot - sum(v for k, v in done.items() if k < s) for s in (0, 10, 20, 40, 60, 80, 88, 89)}
    print("remaining after s steps:", rem, " best:", best)


def sec3() -> None:
    bfut = [fl((j + 1) * S, K) - fl(j * S, K) for j in range(43)]
    starts = [-47, -42, -35, -30, -23, -18, -11, -6]
    inv2 = pow(2, -1, M)
    a = {j: fl(j * S, K) for j in range(-50, 2)}
    Tset = [m for m in range(-48, 0) if a[m] - a[m - 1] == 2 and a[m + 1] - a[m] == 2]
    assert Tset == starts + [-1], Tset
    w = {j: pow(3, -1 - j, M) * pow(inv2, -a[j], M) % M for j in range(-48, 0)}
    base = sum(w[j] * 4 for j in range(-48, 0)) % M
    done: Counter[int] = Counter()
    for ch in product(((0, 0), (0, 1), (1, 0), (1, 1), (1, 2)), repeat=8):
        for last in (0, 1):
            h = dict.fromkeys(range(-48, 0), 0)
            for s, (x, y) in zip(starts, ch):
                h[s], h[s + 1] = x, y
            h[-1] = last
            ok = all(h[j + 1] - h[j] < a[j + 1] - a[j] for j in range(-48, -1))
            assert ok
            u = (base + sum(w[j] * ((4 >> h[j]) - 4) for j in range(-48, 0))) % M
            done[forward(u, 43, bfut, 4, 4)] += 1
    tot = sum(done.values())
    print("sec3 histories", tot, {s: tot - sum(v for k, v in done.items() if k < s) for s in (0, 10, 20, 40, 42, 43)})


def ctrl(S2: int, K2: int, L: int, NF: int) -> None:
    d = 2**S2 - 3**K2

    def a(j: int) -> int:
        return (j * S2) // K2

    b = [a(j + 1) - a(j) for j in range(K2)]
    ML = 3**L
    words = n_ok = n_res = 0
    bad = 0

    def rec(pre: list[int]):
        if len(pre) == K2:
            if pre[0] - pre[-1] < b[K2 - 1]:
                yield tuple(pre)
            return
        for h in range(3):
            if not pre or h - pre[-1] < b[len(pre) - 1]:
                yield from rec(pre + [h])

    for h in rec([]):
        words += 1
        t = [a(i) - h[i] for i in range(K2)]
        x0 = sum(3 ** (K2 - 1 - j) * 2 ** (t[j] - t[0]) for j in range(K2))
        xs = [x0]
        for i in range(1, K2):
            num = 3 * xs[-1] + d
            g = t[i] - t[i - 1]
            assert num % (1 << g) == 0
            xs.append(num >> g)
        Y = [xs[i] * 2 ** (2 - h[i]) for i in range(K2)]
        for i in range(K2):
            r = i * S2 % K2
            A = {j: (r + j * S2) // K2 for j in range(-L, NF + 1)}
            u = sum(pow(3, -1 - j, ML) * pow(2, A[j], ML) * d * (4 >> h[(i + j) % K2]) for j in range(-L, 0)) % ML
            n_res += u == Y[i]
            bf = [(j + 1) * S2 // K2 - j * S2 // K2 for j in range(NF)]
            n_ok += forward(Y[i], NF, bf, 4, 8, d) == NF
            # mutant: drop the carry (cap 4 everywhere) must reject some
            bad += forward(Y[i], NF, bf, 4, 4, d) < NF
    print(f"world 3x+{d} words {words} states {words * K2}: residue==Y {n_res}, forward pass {n_ok}, mutant(cap 4) rejects {bad}")


if __name__ == "__main__":
    if sys.argv[1] == "enum":
        enum(int(sys.argv[2]))
    elif sys.argv[1] == "sec3":
        sec3()
    else:
        ctrl(*(int(v) for v in sys.argv[2:6]))
