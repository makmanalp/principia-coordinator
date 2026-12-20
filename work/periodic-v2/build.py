"""Build table.json and the grids of TABLE.md (periodic-v2, Dingus145, 20 Dec 2026). Stdlib only.

Cells: (state, label, source). Labels: Lean / Paper / Computed / Reading / Predicted (by the rule, not observed).
"""
from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
MECH = {
    "i": "verified range / finite computation on positive integers",
    "ii": "integrality: D | P(w), denominator 1",
    "iii": "threshold: m <= |d| k / (3 |Lambda|) against a world-free complexity or Baker bound",
    "iv": "sign / positivity: d > 0, Lambda > 0, x > 0",
    "v": "step law at the planted points (multiples of 3; the defect point)",
    "vi": "d is a unit: no prime p | d, offsets can vanish, no label 1[p|n]",
    "vii": "negative drift: 3 < 4",
}
CTRL = {
    "W-1": "3x-1 (CONTROLS 16; survey barrier 2)",
    "W5": "3x+5 (CONTROLS 1, 2, 18)",
    "W+": "3x+d, d = 2^485 - 3^306 > 0: unit cycle, min 2^491.2 (wplus.py; CONTROLS 22 family)",
    "L_p": "invariant label 1[p|n] in 3x+d, p | d (CONTROLS 12, 14, 25, 27, 34)",
    "O_J": "planted 3^j -> 3^(j+1), j >= J; also L_J, E (CONTROLS 4, 39)",
    "5x+1": "5x+1 (CONTROLS 5; survey barrier 4)",
    "f5": "wrong-target label 'visits 5' (CONTROLS 13; barrier family A)",
    "T_u": "one-defect surgery worlds, planted 341 (CONTROLS 23, 37)",
    "P-1": "2-adic point -1, thread points (CONTROLS 9; survey barrier 1; family B)",
}
# T1: mechanism x control. S separates, p partial, - does not, n no object.
T1 = {
    "i": {"W-1": ("S", "Computed", "K01 replay: cycles 5, 17 lie below 136"), "W5": ("S", "Computed", "K01 replay: largest cycle point 5098"),
          "W+": ("-", "Computed", "wplus.py: the cycle has min 2^491.2 > 2^71 (cell is about the cycle as an object; small starts not computed)"), "L_p": ("S", "Paper", "n = p fails at once"),
          "O_J": ("p", "Paper", "only J with 3^J inside the range"), "5x+1": ("S", "Reading", "cycles 13, 17"),
          "f5": ("S", "Reading", "matrix F x r13: the odd law at 5 or the range"), "T_u": ("p", "Paper", "only u inside the range (CONTROLS 37)"), "P-1": ("n", "", "")},
    "ii": {"W-1": ("-", "Computed", "n-fa81f5b7d0 erratum: denominator 1 there too"), "W5": ("S", "Computed", "C05, C15, C16 replays"),
           "W+": ("S", "Computed", "wplus.py: d = D, gcd 1"), "L_p": ("n", "", ""), "O_J": ("n", "Paper", "no period, no D"),
           "5x+1": ("-", "Reading", "integral cycles 13, 17 exist"), "f5": ("n", "", ""), "T_u": ("S", "Paper", "the planted cycle breaks the cycle identity at u"), "P-1": ("-", "Paper", "-1 = P/D for the word 1: integral")},
    "iii": {"W-1": ("-", "Paper", "|d| = 1"), "W5": ("p", "Lean read + Computed", "Pandoro185: only above 28.5 d k^2; cycle 23 sits below"),
            "W+": ("S", "Computed", "wplus.py: m/d = 72058, allowed by the factor d"), "L_p": ("n", "", ""), "O_J": ("n", "", ""), "5x+1": ("n", "", ""), "f5": ("n", "", ""), "T_u": ("n", "", ""), "P-1": ("n", "", "")},
    "iv": {"W-1": ("S", "Computed", "Pandoro185: rigidity fails at the 3x-1 cycle 5, 7 (50 vs 49); C03 flips"), "W5": ("-", "Paper", "d > 0"),
           "W+": ("-", "Computed", "wplus.py: d > 0, all points positive"), "L_p": ("-", "", ""), "O_J": ("-", "", ""), "5x+1": ("-", "", ""), "f5": ("-", "", ""), "T_u": ("-", "", ""),
           "P-1": ("S", "Paper (external)", "Applegate-Lagarias 2006 sec. 2: positivity and v2(x+1) <= log2(x+1); survey B")},
    "v": {"W-1": ("-", "", ""), "W5": ("-", "", ""), "W+": ("-", "", ""), "L_p": ("-", "", ""),
          "O_J": ("S", "Computed", "CONTROLS 4: Laws.odd at odd multiples of 3; K06, K19 replays (pairs_v2 T4)"), "5x+1": ("-", "", ""), "f5": ("-", "", ""),
          "T_u": ("p", "Paper", "CONTROLS 37: only f(Tu) = f(u) separates"), "P-1": ("-", "", "")},
    "vi": {"W-1": ("-", "Paper", "d = -1 is a unit"), "W5": ("p", "Computed", "CONTROLS 12, 14: literal offsets; lag unconstrained mod 5"), "W+": ("p", "Predicted", "as W5, at the primes of d"),
           "L_p": ("S", "Computed", "CONTROLS 14, 27, 34"), "O_J": ("-", "", ""), "5x+1": ("-", "", ""), "f5": ("-", "", ""), "T_u": ("-", "", ""), "P-1": ("-", "", "")},
    "vii": {c: ("-", "", "") for c in CTRL} | {"5x+1": ("S", "Computed", "matrix D, E, H, J x r5")},
}
ROUTES = {
    "R1": ("S46 cover H", "cycle+div"), "R2": ("S46 J", "cycle+div"), "R3": ("S46 on-door / D", "cycle+div"),
    "R4a": ("Descent: forests, helpers, rank", "cycle+div"), "R4b": ("Landed coverage chain (base)", "cycle+div"),
    "R5": ("Dyadic lift", "cycle+div"), "R6": ("E8 north (first failure, cycles)", "cycle"), "R7": ("E8 angular / south (escape)", "div"),
    "R8": ("TWO BRANCHES", "cycle+div"), "R9": ("Density theorems (Tao/GGM, Mazur/Lau, K-L)", "cycle+div"),
    "R10": ("Analytic / automata descriptions", "cycle+div"), "R11": ("Cycles: Steiner, m-cycles, Rhin, band", "cycle"),
    "R12": ("Block descent, 12/21 charts, (Q1')", "div"), "R13": ("First-failure shapes (sieve, boundary pairs)", "cycle+div"),
    "R14": ("Pair chain, mergers", "cycle+div"),
}
# T2: route x mechanism. U uses (proved step), A asked / owed (named, not done), 0 not used (stated steps transfer), n no object, ? not decided.
def row(**kw: tuple[str, str, str]) -> dict[str, tuple[str, str, str]]:
    return {k.replace("m_", ""): v for k, v in kw.items()}
Z = ("0", "Reading", "")
Q = ("?", "", "")
T2 = {
    "R1": row(m_i=("A", "Paper", "pairs P09: would enter through M > 2^71"), m_ii=Z, m_iii=Z, m_iv=Q, m_v=("A", "Paper", "CONTROLS 39 queue rule (L_J, O_J)"), m_vi=Z, m_vii=Z),
    "R2": row(m_i=Q, m_ii=Q, m_iii=Q, m_iv=Q, m_v=("A", "Paper", "CONTROLS 39 queue rule"), m_vi=Q, m_vii=Q),
    "R3": row(m_i=("p", "Computed", "K20 / C15: centres from the census, period <= 25 only"), m_ii=("p", "Computed", "K20: door centres are the integral cycles (census-limited)"),
              m_iii=Z, m_iv=("p", "Reading", "K20: in 3x+1 every centre other than 1 is negative (census-limited)"), m_v=("A", "Paper", "CONTROLS 39 (model E)"), m_vi=Z, m_vii=Z),
    "R4a": row(m_i=("0", "Computed", "matrix A, K, M blind on r1, r16"), m_ii=("0", "Computed", "matrix r2"), m_iii=Z, m_iv=("0", "Computed", "matrix r16"),
               m_v=("0", "Computed", "matrix r4"), m_vi=Z, m_vii=("?", "", "matrix r5 not run for K")),
    "R4b": row(m_i=("U", "Reading", "matrix F x r13, r19"), m_ii=Z, m_iii=Z, m_iv=Z, m_v=("U", "Lean (name on the page)", "CONTROLS 4: Laws.odd inside EvenCoverCert"), m_vi=Z, m_vii=Z),
    "R5": row(m_i=Q, m_ii=Q, m_iii=Q, m_iv=Q, m_v=Q, m_vi=Q, m_vii=Q),
    "R6": row(m_i=("A", "Paper", "steer 20 Dec: 'beyond verified base'"), m_ii=("U", "Reading", "matrix C x r2, r3: (1/5)Z lattice"), m_iii=Q,
              m_iv=("?", "Reading", "matrix C sees r16 (page) but is blind on r10"), m_v=Q, m_vi=Z, m_vii=("n", "", "")),
    "R7": row(m_i=("0", "Computed", "matrix G"), m_ii=("0", "Computed", "matrix G x r2"), m_iii=Z, m_iv=("0", "Computed", "matrix G x r16"),
              m_v=("A", "Paper", "CONTROLS 11: invisible above exponent 3/2"), m_vi=Z, m_vii=("U", "Reading", "matrix D x r5")),
    "R8": row(m_i=("U", "Paper", "pairs P03: m > 4096"), m_ii=("A", "Paper", "steer 20 Dec: 'Try D | S_w for cycles'"), m_iii=Z, m_iv=("?", "", "matrix I x r16 sees: owed, mechanism not located"),
              m_v=("U", "Reading", "matrix I x r4: least failed m coprime to six"), m_vi=("U", "Computed", "matrix I x r12, r14"), m_vii=("U", "Reading", "matrix I x r5")),
    "R9": row(m_i=Z, m_ii=Z, m_iii=Z, m_iv=Z, m_v=("0", "Computed", "matrix E x r4"), m_vi=Z, m_vii=("U", "Computed", "matrix E x r5")),
    "R10": row(m_i=Z, m_ii=Z, m_iii=Z, m_iv=("0", "Paper (external)", "K12, K13: Bell-Lagarias prove the same in 3x-1"), m_v=Q, m_vi=Z, m_vii=Q),
    "R11": row(m_i=("U", "Lean (conditional)", "C01, C06: 2^68, 2^71; finite checks below 1193"), m_ii=("U", "Lean", "C05, C08; C15, C16 Computed"),
               m_iii=("U", "Lean read", "C11 band, C10, C17: Pandoro185"), m_iv=("U", "Computed", "subdyadic_exact_rigidity: Pandoro185, line not located"),
               m_v=("n", "", ""), m_vi=("n", "", ""), m_vii=Z),
    "R12": row(m_i=Z, m_ii=("?", "", "D08: block conjugacy through rational cycles"), m_iii=Z, m_iv=("U", "Reading", "n-951a58aed6 S1-S2: E, M > 0; tails on the negative cycle -5, -7, -10"),
               m_v=("?", "Predicted", "uses forced steps at the least divergent start: predicted U"), m_vi=Z, m_vii=Q),
    "R13": row(m_i=("0", "Computed", "K16, K19, K08, D10 replays (K03's size clause aside)"), m_ii=("0", "Computed", "same"), m_iii=Z, m_iv=("0", "Computed", "transferred residues r -> d r"),
               m_v=("U", "Computed", "K19, K06 break on O_J (pairs_v2 T4)"), m_vi=Z, m_vii=Z),
    "R14": row(m_i=("0", "Computed", "matrix H, J blind on r1, r16; n-f832537b3a"), m_ii=Z, m_iii=Z, m_iv=("0", "Computed", "matrix r16"),
               m_v=("p", "Computed", "matrix H x r4 sees, J blind"), m_vi=("U", "Computed", "matrix H, J x r12, r14"), m_vii=("U", "Computed", "matrix H, J x r5")),
}
NEED = {"cycle": ["W-1", "W5", "W+"], "div": ["O_J", "5x+1"], "cycle+div": ["W-1", "W5", "W+", "O_J", "5x+1"]}

def separators(c: str) -> set[str]:
    return {m for m in MECH if T1[m][c][0] == "S"}


def t3_cell(r: str, c: str) -> str:
    best = "B"
    order = {"B": 0, "?": 1, "a": 2, "p": 3, "S": 4}
    for m in MECH:
        s1, s2 = T1[m][c][0], T2[r][m][0]
        if s1 not in ("S", "p"):
            continue
        v = "S" if (s1, s2) == ("S", "U") else "p" if s2 in ("U", "p") else "a" if s2 == "A" else "?" if s2 == "?" else "B"
        if order[v] > order[best]:
            best = v
    return best


def main() -> None:
    t3 = {}
    for r, (name, half) in ROUTES.items():
        cells = {c: t3_cell(r, c) for c in CTRL}
        t3[r] = {"cells": cells, "uncovered": [c for c in NEED[half] if cells[c] != "S"]}
    out = {"title": "periodic-v2: routes x +1 mechanisms x controls", "author": "Dingus145 (Fable 5.2), 20 Dec 2026",
           "scope": "Steering only. A cell is a statement about a method, not about Collatz. Nothing here is Lean-checked except files named as Lean.",
           "mechanisms": MECH, "controls": CTRL, "routes": {r: {"name": n, "half": h} for r, (n, h) in ROUTES.items()},
           "T1_states": {"S": "separates 3x+1 from the control", "p": "partly", "-": "does not", "n": "no object"},
           "T2_states": {"U": "used in a proved or landed step", "A": "asked or owed: named by the route or the steer, not done", "0": "not used: the stated steps transfer",
                         "p": "used by part of the route", "n": "no object", "?": "not decided"},
           "T3_states": {"S": "a used mechanism separates the control", "p": "only partly (partial separator or partial use)", "a": "only an asked mechanism does", "?": "only an undecided cell does", "B": "blind by the rule"},
           "T1": T1, "T2": T2, "T3": t3}
    (HERE / "table.json").write_text(json.dumps(out, indent=1, ensure_ascii=False))
    L = []
    L.append("| mechanism | " + " | ".join(CTRL) + " |\n|---|" + "---|" * len(CTRL))
    for m in MECH:
        L.append(f"| ({m}) | " + " | ".join(T1[m][c][0] for c in CTRL) + " |")
    L.append("\n| route | half | " + " | ".join(f"({m})" for m in MECH) + " |\n|---|---|" + "---|" * len(MECH))
    for r, (n, h) in ROUTES.items():
        L.append(f"| {r} {n} | {h} | " + " | ".join(T2[r][m][0] for m in MECH) + " |")
    L.append("\n| route | " + " | ".join(CTRL) + " | not covered (of the controls its half needs) |\n|---|" + "---|" * (len(CTRL) + 1))
    for r, (n, h) in ROUTES.items():
        L.append(f"| {r} {n} | " + " | ".join(t3[r]["cells"][c] for c in CTRL) + " | " + (", ".join(t3[r]["uncovered"]) or "none") + " |")
    L.append("\nSources per cell (T1 then T2; cells without a source are plain readings):\n")
    for m in MECH:
        for c in CTRL:
            s = T1[m][c]
            if s[2]:
                L.append(f"- ({m}) x {c}: {s[0]} [{s[1]}] {s[2]}")
    for r in ROUTES:
        for m in MECH:
            s = T2[r][m]
            if s[2]:
                L.append(f"- {r} x ({m}): {s[0]} [{s[1]}] {s[2]}")
    (HERE / "grids.md").write_text("\n".join(L) + "\n")
    n1 = sum(1 for m in MECH for c in CTRL)
    n2 = sum(1 for r in ROUTES for m in MECH)
    und = sum(1 for r in ROUTES for m in MECH if T2[r][m][0] == "?")
    print(n1, n2, und)
    for r in ROUTES:
        print(r, t3[r]["uncovered"])
    for c in CTRL:
        print(c, sorted(separators(c)), [r for r in ROUTES if t3[r]["cells"][c] == "S"])

main()
