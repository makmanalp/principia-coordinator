"""Controls for the mixed-sign descent (CONTROLS rows 1, 2, 16, 40 and mutations).  Exact, stdlib."""
from __future__ import annotations

import cmath
import math
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import (candidates, canon, gaps_of, grows, is_primitive, lyndon, marked_values,
                     values, verify, word_from_gaps)


def orbit_word(x: int, d: int) -> tuple[str, list[int]]:
    w, xs, y = "", [], x
    while True:
        xs.append(y)
        if y % 2:
            w += "1"
            y = (3 * y + d) // 2
        else:
            w += "0"
            y //= 2
        if y == x:
            return w, xs


def show(tag: str, word: str, need_S: bool = True, need_G: bool = True) -> None:
    P, K = len(word), word.count("1")
    D = 2**P - 3**K
    print(f"-- {tag}: word {word if P <= 40 else word[:30] + '...'} (P,K)=({P},{K}) D={D if P <= 40 else 'big'}")
    for row in ("odd", "even"):
        g, _ = gaps_of(word, row)
        if len(g) < 2:
            print(f"   {row}: n={len(g)} (no lag possible)")
            continue
        cs = list(candidates(g, row, need_S=need_S, need_G=need_G))
        print(f"   {row}: gaps {''.join(map(str, g)) if P <= 40 else '...'}  parameter sets with all hypotheses: {len(cs)}")
        for h, a, r, b, gn in cs[:3]:
            v = verify(g, row, h, a, r, b)
            print(f"     (h,a,r,b)=({h},{a},{r},{b}) identity={v['identity']} same_counts={v['same_counts']} "
                  f"primitive_new={v['primitive_new']} rotation={v['rotation']} fwd_at_i0={v['fwd_at_i0']} "
                  f"|min| {float(v['absmin_old']*abs(D)) if P > 40 else v['absmin_old']} -> "
                  f"{float(v['absmin_new']*abs(D)) if P > 40 else v['absmin_new']} "
                  f"val=({v['val1']},{v['val2']}) min_mode={v['min_mode']:.4f}")
        if not cs:
            # say which hypothesis blocks: count sets surviving each stage
            nS = sum(1 for _ in candidates(g, row, need_S=True, need_G=False))
            nM = sum(1 for _ in candidates(g, row, need_S=False, need_G=False))
            nMG = sum(1 for _ in candidates(g, row, need_S=False, need_G=True))
            print(f"     (M) alone: {nM} sets; (M)+(S): {nS}; (M)+(G) without (S): {nMG}")


def balanced(P: int, K: int) -> str:
    return "".join(str((j + 1) * K // P - j * K // P) for j in range(P))


def main() -> None:
    print("=== 1. 3x-1 (reflection: words with D < 0; values are -y) ===")
    for x in (5, 17):
        w, xs = orbit_word(x, -1)
        assert [-v for v in values(w)] == xs
        show(f"3x-1 cycle of {x} {xs}", w)
    print("   census of all primitive words with D<0, P<=14: instances with (S),(M),(G) all true")
    tot = fake = rot = nonprim = up = down = fwd = 0
    ex = None
    exnp = None
    for P in range(3, 15):
        for w in lyndon(P):
            K = w.count("1")
            if K == P or 2**P > 3**K:
                continue
            for row in ("odd", "even"):
                g, _ = gaps_of(w, row)
                if len(g) < 2:
                    continue
                for h, a, r, b, gn in candidates(g, row):
                    v = verify(g, row, h, a, r, b)
                    assert v["identity"] and v["same_counts"] and v["value_formula"]
                    tot += 1
                    fwd += v["fwd_at_i0"]
                    if not v["primitive_new"]:
                        nonprim += 1
                        exnp = exnp or (w, row, h, a, r, b, v["new_word"], v["val1"], v["val2"], v["min_mode"])
                    elif v["rotation"]:
                        rot += 1
                    elif v["absmin_new"] < v["absmin_old"]:
                        down += 1
                    else:
                        up += 1
                        ex = ex or (w, row, h, a, r, b, v["absmin_old"], v["absmin_new"])
    print(f"   instances {tot}: new word non-primitive {nonprim}, rotation of itself {rot}, |min| down {down}, "
          f"|min| up {up}; forward match holds at i0 in {fwd}")
    print("   first '|min| up' witness:", ex)
    print("   first non-primitive witness:", exnp)
    w = word_from_gaps([1, 1, 1, 2, 1, 3, 1, 2], "odd")
    show("anton's block word (11)(12)(13)(12) (D<0)", w)

    print("=== 2. 3x+5 ===")
    for x in (19, 23, 187, 347):
        w, xs = orbit_word(x, 5)
        assert [5 * v for v in values(w)] == xs
        show(f"3x+5 cycle of {x} (min {min(xs)}, len {len(xs)})", w)
        for row in ("odd", "even"):
            g, _ = gaps_of(w, row)
            for h, a, r, b, gn in candidates(g, row):
                wn = word_from_gaps(gn, row)
                print(f"     {row} ({h},{a},{r},{b}) -> integer cycle with minimum {5 * min(values(wn))}")

    print("=== 3. W+ (3x + 2^485 - 3^306) and balanced words at near-critical pairs ===")
    for P, K in ((8, 5), (19, 12), (27, 17), (46, 29), (65, 41), (84, 53), (149, 94), (485, 306)):
        w = balanced(P, K)
        assert w.count("1") == K and is_primitive(w)
        D = 2**P - 3**K
        nmin = min(values(w)) * D
        out = []
        for row in ("odd", "even"):
            g, _ = gaps_of(w, row)
            cs = list(candidates(g, row))
            best = None
            if cs:
                h, a, r, b, gn = cs[0]
                v = verify(g, row, h, a, r, b)
                ok = all(v[c] for c in ("S", "M", "G", "identity", "same_counts", "primitive_new",
                                        "value_formula", "step_value", "step_below", "descent"))
                best = (h, a, r, b, ok, round(math.log2(v["min_new"] * D), 3))
            out.append((row, len(cs), best))
        lo = "1" * K + "0" * (P - K)
        lo_c = [sum(1 for _ in candidates(gaps_of(lo, row)[0], row)) for row in ("odd", "even")]
        print(f"   ({P},{K}) balanced word: log2(min numerator)={math.log2(nmin):.3f}; {out}; "
              f"least-min word 1^K 0^(P-K) candidates {lo_c}")

    print("=== 4. Mutations ===")
    # (a) drop (G)
    found = None
    for P in range(5, 12):
        for w in lyndon(P):
            K = w.count("1")
            if K in (0, P) or 2**P < 3**K:
                continue
            g, _ = gaps_of(w, "odd")
            if len(g) < 2:
                continue
            for h, a, r, b, gn in candidates(g, "odd", need_G=False):
                if min(gn) < 1:
                    V = marked_values(w, "odd")
                    n = len(g)
                    t = lambda i: (i // n) * P + sum(g[: i % n])  # noqa: E731
                    m = min(V)
                    i0 = (V.index(m) - h) % n
                    val = m + F(2) ** (a - (t(i0 + h) - t(i0))) * (V[(i0 - r) % n] - V[i0])
                    found = (w, g, (h, a, r, b), gn, str(m), str(val), val < m)
                    break
            if found:
                break
        if found:
            break
    print("   (a) (G) dropped: word, odd gaps, params, 'new gaps', old min, formula value at i0, value<min:", found)
    # (b) drop (S)
    cnt = bad = 0
    ex = None
    for P in range(5, 15):
        for w in lyndon(P):
            K = w.count("1")
            if K in (0, P) or 2**P < 3**K:
                continue
            g, _ = gaps_of(w, "odd")
            if len(g) < 2:
                continue
            for h, a, r, b, gn in candidates(g, "odd", need_S=False):
                if grows("odd", h, a) and grows("odd", r, b):
                    continue
                cnt += 1
                v = verify(g, "odd", h, a, r, b)
                if not v["descent"] or not v["primitive_new"]:
                    bad += 1
                    ex = ex or (w, g, (h, a, r, b), gn, str(v["min_old"]), str(v["min_new"]), v["primitive_new"])
    print(f"   (b) (S) dropped, D>0, P<=14, odd row: {cnt} instances with (M),(G) but not (S); "
          f"{bad} of them give no descent or a non-primitive word; first:", ex)
    # (c) wrong offset
    g = [1, 2, 1, 3]
    v = verify(g, "odd", 2, 3, 2, 3)
    n, P = 4, 7
    t = lambda i: (i // n) * P + sum(g[: i % n])  # noqa: E731
    bad_id = all(F(2) ** (t(i + 2) + t(i - 2) - t(i) + 1 - t(i)) == F(2) ** (t(i + 2) - 3 - t(i)) + F(2) ** (t(i - 2) + 3 - t(i)) - 1 for i in range(n))
    print(f"   (c) offset b-a replaced by b-a+1 on gaps 1213: identity holds? {bad_id} (true rule: {v['identity']})")

    print("=== 5. Fourier modes, exhaustive small n (odd row: n=K; even row: n=P-K) ===")
    for row in ("odd", "even"):
        worst = (9.0, None)
        cases = 0
        for P in range(3, 27):
            for K in range(1, P):
                if 3**K > 2**P:
                    continue
                n = K if row == "odd" else P - K
                if n < 2 or n > 10:
                    continue
                rr = 2.0 if row == "odd" else 2.0 / 3.0
                lam = rr ** (P / n)
                for h in range(1, n):
                    for a in range(1, P):
                        if not grows(row, h, a):
                            continue
                        for r in range(1, n):
                            for b in range(1, P):
                                if not grows(row, r, b):
                                    continue
                                v1, v2 = F(h * P, n) - a, b - F(r * P, n)
                                assert v1 * v2 < 0, (row, P, K, h, a, r, b)
                                c1, c2 = lam**h * rr ** (-a), lam ** (-r) * rr**b
                                mm = min(abs(c1 * cmath.exp(2j * math.pi * h * j / n)
                                             + c2 * cmath.exp(-2j * math.pi * r * j / n) - 1) for j in range(n))
                                cases += 1
                                if mm < worst[0]:
                                    worst = (mm, (P, K, h, a, r, b))
        print(f"   {row}: {cases} parameter cases, valuations of opposite sign in all; least |eigenvalue| {worst}")


main()
