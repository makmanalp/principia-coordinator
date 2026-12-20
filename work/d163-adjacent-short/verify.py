"""Replays every computed claim of the d163 note.  usage: python3 verify.py   (stdlib, about a minute)"""
from __future__ import annotations

import time

import lang as L
import wd as W


def dates(w):
    t = [0]
    for g in w:
        t.append(t[-1] + g)
    return t


def family_check(s: int, r: int, k: int, RA: set[int], RB: set[int], const_shift: int = 0, step: int = 1):
    """Renewal polynomial of the code {A^k B, A^(k+step) B} on L(RA,RB): P = z^l2 + 2^(tau2-tau1) z^l1 - 2^tau2.
    Returns (number of windows, first failing window or None)."""
    l1, l2 = r + k * s, r + (k + step) * s
    tau1, tau2 = l1 + k + 1, l2 + k + step + 1
    F = L.factors(s, r, l2 + 2, RA, RB)
    for w in sorted(F):
        t = dates(w)
        ws = []
        for i in (0, 1):
            val = 2 ** t[i + l2] + 2 ** (tau2 - tau1) * 2 ** t[i + l1] - 2 ** (tau2 + const_shift) * 2 ** t[i]
            if val <= 0 or val & (val - 1):
                return len(F), (w, val)
            if const_shift == 0 and val.bit_length() - 1 != t[i + l1] + t[i + l2] - t[i] - tau1:
                return len(F), (w, val)
            ws.append(val.bit_length() - 1)
        if ws[1] <= ws[0]:
            return len(F), (w, "dates not increasing")
    return len(F), None


def main() -> None:
    t0 = time.time()
    print("1. WD subshifts containing AA (every node passes the exact schedule identity; see wd.py)")
    for s, r, LMAX in ((1, 3, 10), (2, 5, 14)):
        rows = [x for x in W.table(s, r, LMAX) if x[5]]
        ok = [x for x in rows if x[6] < W.LAM]
        print(f"   (s,r)=({s},{r}) l2<={LMAX}: {len(rows)} aperiodic WD subshifts with AA, {len(ok)} with least mean gap < log2(3)")
        for l1, c1, l2, c2, nn, _aa, lo, hi, desc in ok:
            print(f"      WD({l1},{c1};{l2},{c2})  P = z^{l2} + 2^{l2 + c2 - l1 - c1} z^{l1} - 2^{l2 + c2}  mean gap {lo:.3f}..{hi:.3f}  forbidden: {desc}")

    print("2. Family {A^k B, A^(k+1) B}: P = z^(r+(k+1)s) + 2^(s+1) z^(r+ks) - 2^(r+(k+1)(s+1)+1), all windows")
    allok = True
    for s, r in ((1, 2), (1, 3), (1, 4), (2, 3), (2, 5), (2, 7), (3, 7), (3, 10), (4, 9)):
        res = []
        for k in (1, 2, 3, 4, 5):
            n, bad = family_check(s, r, k, {k, k + 1}, {1})
            res.append(f"k={k}:{n}w {'ok' if bad is None else 'FAIL'}")
            allok &= bad is None
        print(f"   (s,r)=({s},{r}) " + " ".join(res))
    assert allok

    print("2b. Run lengths {k, k+j} with isolated long spacings: P = z^(r+(k+j)s) + 2^(j(s+1)) z^(r+ks) - 2^(r+(k+j)s+k+j+1)")
    print("    claim: valid on every window iff j <= k+1 (r > 2s); three lengths {k,k+1,k+2} rejected")
    for s, r in ((1, 3), (1, 4), (2, 5), (2, 7), (3, 7), (3, 10), (4, 9)):
        res = []
        for k in (0, 1, 2, 3, 4):
            okj = []
            for j in range(1, 7):
                RA = {k, k + j} - {0}
                RB = {1} if k else {1, 2, 3, 4, 5, 6, 7, 8}
                if k == 0 and j > 1:
                    continue  # k = 0 means BB allowed; only j = 1 (the P_2 code {B, AB}) is in the claim
                _n, bad = family_check(s, r, k, RA, RB, step=j)
                assert (bad is None) == (j <= k + 1), (s, r, k, j, bad)
                if bad is None:
                    okj.append(j)
            if k:
                _n, bad = family_check(s, r, k, {k, k + 1, k + 2}, {1}, step=2)
                assert bad is not None
            res.append(f"k={k}: j in {okj}")
        print(f"   (s,r)=({s},{r}) " + "; ".join(res))

    print("3. Negative controls (the tool must fail outside its family; witness window and value shown)")
    for s, r in ((1, 3), (2, 5)):
        for name, RA, RB in (("BB allowed", {1, 2}, {1, 2}), ("AAA allowed", {1, 2, 3}, {1}), ("A-runs 1 or 3", {1, 3}, {1})):
            n, bad = family_check(s, r, 1, RA, RB)
            assert bad is not None
            print(f"   (s,r)=({s},{r}) k=1 on [{name}]: rejected at {''.join(map(str, bad[0]))} -> {bad[1]}")
        n, bad = family_check(s, r, 1, {1, 2}, {1}, const_shift=1)
        assert bad is not None
        print(f"   (s,r)=({s},{r}) k=1 mutant (constant doubled): rejected at {''.join(map(str, bad[0]))} -> {bad[1]}")

    print("4. Exhaustive search, all signed schedules of degree <= d, any odd D, no root asked (Dingus162 engine)")
    cases = [(1, 3, 14, {1, 2}, {1, 2}), (1, 3, 14, {1, 2, 3}, {1}), (2, 5, 16, {1, 2}, {1, 2}), (2, 5, 16, {1, 2, 3}, {1}),
             (1, 3, 8, {1, 2}, {1}), (2, 5, 10, {1, 2}, {1})]
    for s, r, d, RA, RB in cases:
        t1 = time.time()
        verts, _edges, polys, nodes = L.search(s, r, d, RA, RB, True, maxsol=60)
        nm = [p for p in polys if L.nonmonomial(p[0])]
        l1, l2 = r + s, r + 2 * s
        target = [0] * (d + 1)
        if l2 <= d:
            target[l2], target[l1], target[0] = 1, 2 ** (s + 1), -2 ** (l2 + 3)
        found = any(p[0] == target for p in polys)
        print(f"   (s,r)=({s},{r}) A-runs {sorted(RA)} B-runs {sorted(RB)} d<={d}: windows {len(verts)}, schedules {len(polys)}, "
              f"non-monomial {len(nm)}" + (f", contains P_(AB,AAB): {found}" if RB == {1} and RA == {1, 2} else "") + f"  [{time.time() - t1:.0f}s]")
        if RA != {1, 2} or RB != {1}:
            assert not nm
        else:
            assert found

    print("4b. Defect words in a long A background, A^n w A^n: all signed schedules of degree <= d (no root asked)")
    import os
    import sys
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "d162-wide-spacings"))
    import search as S
    import sub as SB
    for s, r, d in ((1, 3, 7), (2, 5, 8)):
        res = []
        for w in ("B", "BB", "BAB", "BAAB", "BABAB", "BBAB"):
            sols = SB.run(s, r, d, [f"A:{w}:A"], True, True)
            nm = [1 for g, _k in sols if sum(1 for c in S.poly(g, d)[0] if c) > 1]
            assert not nm, (s, r, d, w)
            res.append(f"{w}:{len(sols)} monomials")
        print(f"   (s,r)=({s},{r}) d<={d}: " + ", ".join(res))

    print("5. Positive root of P_(AB,AAB): a + b = 1, block fixed points distinct, sign at q = 3, 5")
    for s, r in ((1, 3), (1, 4), (2, 5), (2, 6), (3, 7)):
        l1, l2 = r + s, r + 2 * s
        tau1, tau2 = l1 + 2, l2 + 3
        P = lambda z: z ** l2 + 2 ** (tau2 - tau1) * z ** l1 - 2 ** tau2  # noqa: E731
        lo, hi = 2.0, 4.0
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if P(mid) < 0 else (lo, mid)
        R = lo
        a, b = R ** l1 / 2 ** tau1, R ** l2 / 2 ** tau2
        fix = []
        for word in ("AB", "AAB"):
            g = [x for ch in word for x in L.block(ch, s, r)]
            # forward block map U -> rho (U - kappa):  U_{i+1} = (R / 2^e)(U_i - 1) composed along the block
            m, c = 1.0, 0.0
            for e in g:
                m, c = m * R / 2 ** e, (c - 1) * R / 2 ** e
            fix.append(c / (1 - m))
        print(f"   (s,r)=({s},{r}) R0={R:.6f} a+b={a + b:.12f} fixed points {fix[0]:.6f} != {fix[1]:.6f}  P(3)={P(3)} P(5)>0: {P(5) > 0}")
        assert abs(a + b - 1) < 1e-9 and abs(fix[0] - fix[1]) > 1e-6
    print(f"ALL CHECKS PASS  [{time.time() - t0:.0f}s]")


if __name__ == "__main__":
    main()
