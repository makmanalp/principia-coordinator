"""Census of descent-reducible primitive cyclic words, by (P, K) with D = 2^P - 3^K > 0.
usage: census.py PMIN PMAX [crit]   (crit: only K = largest K with 3^K < 2^P)
Every candidate found is replayed with descent.verify (all of them for P <= VERIFY_ALL, else the
first per row).  Any failed replay aborts.  Stdlib, exact."""
from __future__ import annotations

import sys
from fractions import Fraction as F

import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, canon, word_from_gaps, gaps_of, kcrit, lyndon, values, verify

VERIFY_ALL = 14
CHECKS = ("S", "M", "G", "identity", "same_counts", "primitive_new", "value_formula",
          "bwd_at_i0", "growth_back", "step_value", "step_below", "descent")


def main() -> None:
    pmin, pmax = int(sys.argv[1]), int(sys.argv[2])
    crit = len(sys.argv) > 3
    print("P K D words red_odd red_even red_either irreducible | minword_irred maxminword_red "
          "Mirr/Mall  replays min_mode  n_irr_shown")
    for P in range(pmin, pmax + 1):
        byK: dict[int, list[str]] = {}
        kc = kcrit(P)
        for w in lyndon(P):
            K = w.count("1")
            if 1 <= K <= kc and K < P and (not crit or K == kc):
                byK.setdefault(K, []).append(w)
        for K in sorted(byK):
            ws = byK[K]
            ro = re = both = 0
            dual_bad = 0
            replays = 0
            minmode = 9.0
            irr: list[tuple[F, str]] = []
            mins: list[tuple[F, str, bool]] = []
            for w in ws:
                red = {}
                sig = {}
                for row in ("odd", "even"):
                    g, _ = gaps_of(w, row)
                    first = True
                    sg = set()
                    for h, a, r, b, gn in candidates(g, row):
                        if first or P <= VERIFY_ALL:
                            v = verify(g, row, h, a, r, b)
                            bad = [c for c in CHECKS if not v[c]]
                            if bad or v["fwd_at_i0"] or not (v["val1"] * v["val2"] < 0):
                                print("REPLAY FAILED", w, row, h, a, r, b, bad, v)
                                sys.exit(1)
                            replays += 1
                            minmode = min(minmode, v["min_mode"])
                        first = False
                        # row-free signature: odd (h,a,r,b) <-> even (a-h,a,b-r,b), same image word
                        hh, rr = (h, r) if row == "odd" else (a - h, b - r)
                        sg.add((hh, a, rr, b, canon(word_from_gaps(gn, row))))
                    red[row] = not first
                    sig[row] = sg
                if sig["odd"] != sig["even"]:
                    dual_bad += 1
                    print("DUALITY MISMATCH", w, sorted(sig["odd"] ^ sig["even"])[:4], flush=True)
                ro += red["odd"]
                re += red["even"]
                e = red["odd"] or red["even"]
                both += e
                m = min(values(w))
                mins.append((m, w, e))
                if not e:
                    irr.append((m, w))
            mins.sort()
            minword_irred = not mins[0][2]
            maxmin_red = mins[-1][2]
            mirr = max(irr)[0] if irr else F(0)
            ratio = float(mirr / mins[-1][0])
            print(P, K, 2**P - 3**K, len(ws), ro, re, both, len(ws) - both, "|", minword_irred,
                  maxmin_red, f"{ratio:.4f}", replays, f"{minmode:.4f}", f"dualbad={dual_bad}",
                  " ".join(w for _, w in sorted(irr, reverse=True)[:3]), flush=True)


main()
