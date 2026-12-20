"""Exact control checks for the complexity-contradiction moonshot (Dingus148), blind round.

Stdlib only.  Worlds: T_d(n) = n/2 (n even), (3n+d)/2 (n odd).
Run:  python3 -I work/d148-complexity/controls.py > work/d148-complexity/controls_out.txt

Part A  torsion class beta_w = P(w)/D mod 1: world d has the cycle with parity word w
        iff ord(beta_w) divides d.  Exhaustive over words of length <= KMAX, plus the
        long cycles of 3x+5, the 3x-1 cycles and the balanced word of W+.
Part B  one-way cut complexity (row count / GF(2) rank) of basin labels in worlds 5, -1, 1.
Part C  stay-above times of b-bit seeds (the 'biased predictor' side).
Part D  hyperfinite cut of the windowed functional graph (rank-fraction dilution).
"""
from __future__ import annotations

from math import gcd, log2

KMAX = 18
NTAB = 1 << 21
WORLDS: tuple[int, ...] = (1, 5, -1)


def step(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def word_P(bits: list[int]) -> tuple[int, int]:
    """Return (n, P(w)): 2^k x_k = 3^n x_0 + d P(w) along the word."""
    ones_after = 0
    p = 0
    for i in range(len(bits) - 1, -1, -1):
        if bits[i]:
            p += 3**ones_after << i
            ones_after += 1
    return ones_after, p


def is_primitive(bits: list[int]) -> bool:
    k = len(bits)
    return all(bits != bits[s:] + bits[:s] for s in range(1, k) if k % s == 0)


def min_rotation(bits: list[int]) -> tuple[int, ...]:
    return min(tuple(bits[s:] + bits[:s]) for s in range(len(bits)))


def part_a() -> None:
    print("== Part A: order of beta_w = P(w)/D in Q/Z ==")
    print("k | words n>=1 | D>0: ord=1 | ord=5 | ord=|D| (full) || D<0: ord=1 | ord=5 | full")
    special: dict[tuple[int, int], set[tuple[int, ...]]] = {}
    for k in range(1, KMAX + 1):
        c = {(s, t): 0 for s in (1, -1) for t in ("1", "5", "full")}
        tot = 0
        pow3 = [3**j for j in range(k + 1)]
        for v in range(1, 1 << k):
            ones_after = 0
            p = 0
            for i in range(k - 1, -1, -1):
                if (v >> i) & 1:
                    p += pow3[ones_after] << i
                    ones_after += 1
            dd = (1 << k) - pow3[ones_after]
            sgn = 1 if dd > 0 else -1
            a = abs(dd)
            o = a // gcd(a, p)
            tot += 1
            if o == a and a > 1:
                c[(sgn, "full")] += 1
            if o in (1, 5):
                c[(sgn, str(o))] += 1
                bits = [(v >> i) & 1 for i in range(k)]
                if is_primitive(bits):
                    special.setdefault((sgn, o), set()).add(min_rotation(bits))
        print(
            f"{k} | {tot} | {c[(1, '1')]} | {c[(1, '5')]} | {c[(1, 'full')]} || "
            f"{c[(-1, '1')]} | {c[(-1, '5')]} | {c[(-1, 'full')]}"
        )
    print(f"primitive necklaces with ord 1 or 5 (k <= {KMAX}); cycle = d*P/D in the smallest world d = ord:")
    for (sgn, o), ws in sorted(special.items()):
        for w in sorted(ws, key=len):
            n, _ = word_P(list(w))
            dd = (1 << len(w)) - 3**n
            xs: list[int] = []
            bits = list(w)
            for s in range(len(w)):
                _, rp = word_P(bits[s:] + bits[:s])
                assert (o * rp) % dd == 0
                xs.append(o * rp // dd)
            print(f"  sign(D)={sgn:+d} ord={o} k={len(w)} n={n} D={dd} word={''.join(map(str, w))} x-range=({min(xs)},{max(xs)})")
    print("direct: cycles of the control worlds, their word, D, ord(beta_w)")
    for d, starts in ((5, (1, 5, 19, 23, 187, 347)), (-1, (1, 5, 17)), (1, (1,))):
        for x0 in starts:
            bits2: list[int] = []
            x = x0
            while True:
                bits2.append(x % 2)
                x = step(x, d)
                if x == x0:
                    break
            n, p = word_P(bits2)
            dd = (1 << len(bits2)) - 3**n
            a = abs(dd)
            assert d * p == x0 * dd
            o = a // gcd(a, p)
            print(f"  world {d:+d} start {x0}: k={len(bits2)} n={n} D={dd} ord(beta_w)={o} (divides |d|: {abs(d) % o == 0})")
    k, n = 485, 306
    bits3 = [((i + 1) * n) // k - (i * n) // k for i in range(k)]
    n3, p3 = word_P(bits3)
    dd = (1 << k) - 3**n
    assert n3 == n and dd > 0
    g = gcd(dd, p3)
    x = p3  # world d = D: x = d P / D = P
    orbit: list[int] = []
    for i in range(k):
        assert x % 2 == bits3[i]
        orbit.append(x)
        x = step(x, dd)
    assert x == p3
    m = min(orbit)
    print(f"  W+ (d = D = 2^485-3^306, log2 D = {log2(dd):.2f}): balanced word is a cycle of 3x+D: True; "
          f"log2(min) = {log2(m):.2f}, min/d = {m // dd}, max/min = {max(orbit) / m:.3f}")
    print(f"  W+ word in world 1: gcd(D, P) = {g}, log2 ord(beta_w) = {log2(dd // g):.2f} (a cycle of 3x+1 iff ord = 1)")


def label_table(d: int) -> list[int]:
    """lab[n] = minimum of the cycle the T_d-orbit of n enters, for 0 < n < NTAB."""
    lab = [0] * NTAB
    small = 4096
    for n in range(1, small):
        seen: dict[int, int] = {}
        x = n
        while x not in seen:
            seen[x] = len(seen)
            x = step(x, d)
        lab[n] = min(y for y, t in seen.items() if t >= seen[x])
    for n in range(small, NTAB):
        x = n
        while x >= n:
            x = step(x, d)
        lab[n] = lab[x]
    return lab


def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for r in rows:
        while r:
            hb = r.bit_length() - 1
            if hb in basis:
                r ^= basis[hb]
            else:
                basis[hb] = r
                break
    return len(basis)


def part_b(tabs: dict[int, list[int]]) -> None:
    print("== Part B: one-way cut complexity of the basin label f(n) = cycle reached ==")
    print("rows = residues r mod 2^m, columns 1 <= h <= 512, entry f(r + 2^m h). 'distinct' = number of distinct rows")
    print("(= states an LSB-first automaton needs at cut m); 'rank2' = GF(2) rank of [f != main cycle].")
    hh = 512
    for d in WORLDS:
        lab = tabs[d]
        cnt: dict[int, int] = {}
        for n in range(1, NTAB):
            cnt[lab[n]] = cnt.get(lab[n], 0) + 1
        main = max(cnt, key=lambda c: cnt[c])
        shares = ", ".join(f"{c}:{cnt[c] / (NTAB - 1):.4f}" for c in sorted(cnt))
        print(f"world {d:+d}: basin shares on [1,2^21): {shares}")
        line = []
        for m in range(1, 12):
            rows_b: set[tuple[int, ...]] = set()
            rows_i: list[int] = []
            for r in range(1 << m):
                vals = tuple(lab[r + (h << m)] for h in range(1, hh + 1))
                rows_b.add(vals)
                bitsrow = 0
                for h, v in enumerate(vals):
                    if v != main:
                        bitsrow |= 1 << h
                rows_i.append(bitsrow)
            line.append(f"m={m}: {len(rows_b)}/{1 << m}, rank2 {gf2_rank(rows_i)}")
        print("  distinct rows; " + "; ".join(line))


def part_c(tabs: dict[int, list[int]]) -> None:
    print("== Part C: stay-above time sigma(x) = least j with T_d^j(x) < x, over odd b-bit seeds ==")
    print("world | b | max finite sigma | max sigma / b | seeds that never drop below themselves")
    for d in WORLDS:
        lab = tabs[d]
        for b in (4, 6, 8, 10, 12, 14, 16, 18, 20):
            best = 0
            never: list[int] = []
            for x0 in range((1 << (b - 1)) + 1, 1 << b, 2):
                if lab[x0] > x0:
                    never.append(x0)  # flows into a cycle lying above it (may still dip first: checked below)
                x = x0
                j = 0
                while x >= x0 and j < 5000:
                    x = step(x, d)
                    j += 1
                if j == 5000:
                    if not never or never[-1] != x0:
                        never.append(x0)
                    continue
                if never and never[-1] == x0:
                    never.pop()
                if j > best:
                    best = j
            print(f"{d:+d} | {b} | {best} | {best / b:.2f} | {len(never)}: {never[:8]}")


def part_d() -> None:
    print("== Part D: hyperfinite cut of the functional graph of T_d on [1,N], N = 2^16 ==")
    print("cut = all vertices at height == c mod h above the sinks/cycles (best c); pieces are labelled trees of height < h")
    print("world | h | cut fraction | max piece | distinct piece types | share of vertices in 20 commonest types | cyclic vertices")
    big = 1 << 16
    for d in WORLDS:
        ht = [-1] * (big + 1)
        cyc = 0
        for n in range(1, big + 1):
            if ht[n] >= 0:
                continue
            path: list[int] = []
            pos: dict[int, int] = {}
            x = n
            while True:
                if x > big or x < 1:
                    base = -1
                    break
                if ht[x] >= 0:
                    base = ht[x]
                    break
                if x in pos:
                    for y in path[pos[x]:]:
                        ht[y] = 0
                        cyc += 1
                    path = path[: pos[x]]
                    base = 0
                    break
                pos[x] = len(path)
                path.append(x)
                x = step(x, d)
            for y in reversed(path):
                base += 1
                ht[y] = base
        for h in (4, 6, 8, 10):
            counts = [0] * h
            for n in range(1, big + 1):
                counts[ht[n] % h] += 1
            best_c = min(range(h), key=lambda c: counts[c])
            cut = counts[best_c]
            intern: dict[tuple[int, int], int] = {}

            def ttype(v: int) -> tuple[int, int]:
                e = 2 * v if 2 * v <= big else 0
                q = 2 * v - d
                o = q // 3 if q % 3 == 0 and 0 < q // 3 <= big else 0
                res: list[tuple[int, int]] = []
                for u in (e, o):
                    if u and ht[u] == ht[v] + 1 and ht[u] % h != best_c:
                        res.append(ttype(u))
                    else:
                        res.append((0, 0))
                tid = intern.setdefault((res[0][0], res[1][0]), len(intern) + 1)
                return tid, 1 + res[0][1] + res[1][1]

            types: dict[int, int] = {}
            mx = 0
            for v in range(1, big + 1):
                if ht[v] % h == best_c:
                    continue
                par = step(v, d)
                if par > big or par < 1 or ht[par] % h == best_c or ht[par] != ht[v] - 1:
                    tid, sz = ttype(v)
                    types[tid] = types.get(tid, 0) + sz
                    mx = max(mx, sz)
            top = sum(sorted(types.values(), reverse=True)[:20])
            print(f"{d:+d} | {h} | {cut / big:.4f} | {mx} | {len(types)} | {top / big:.3f} | {cyc}")


def main() -> None:
    part_a()
    tabs = {d: label_table(d) for d in WORLDS}
    part_b(tabs)
    part_c(tabs)
    part_d()


if __name__ == "__main__":
    main()
