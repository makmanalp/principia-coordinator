#!/usr/bin/env python3
"""Summarize tables.py JSON lines: |C_k|, v-marginal on C_k vs unconditioned, joint vs product (stdlib)."""

from __future__ import annotations

import json
import math
import sys


def summarize(d: dict) -> dict:
    c = d["c"]
    nonreach = (lambda lab: lab != "1") if c != 1 else (lambda lab: lab == "1")  # c=1: 'slow'
    jc: dict[str, int] = d["joint_C"]
    nC = d["C"]
    labs = sorted({x for key in list(jc) + list(d["joint_all"]) for x in key.split("|")}, key=int)
    pu = {a: sum(v for key, v in jc.items() if key.split("|")[0] == a) / nC for a in labs} if nC else {}
    pv = {b: sum(v for key, v in jc.items() if key.split("|")[1] == b) / nC for b in labs} if nC else {}
    rows = d["rows"]
    nu = sum(v for b, v in d["marg_v_all"].items() if nonreach(b)) / rows
    pC = sum(pv[b] for b in labs if nonreach(b)) if nC else float("nan")
    se = math.sqrt(pC * (1 - pC) / nC) if nC else float("nan")
    tv = 0.5 * sum(abs(jc.get(f"{a}|{b}", 0) / nC - pu[a] * pv[b]) for a in labs for b in labs) if nC else 0
    chi2 = 0.0
    for a in (labs if nC else []):
        for b in labs:
            e = nC * pu[a] * pv[b]
            if e > 0:
                chi2 += (jc.get(f"{a}|{b}", 0) - e) ** 2 / e
    dis_C = sum(v for key, v in jc.items() if key.split("|")[0] != key.split("|")[1]) / nC if nC else 0
    dis_prod = 1 - sum(pu[a] * pv[a] for a in labs) if nC else 0
    # forward violation in the brief's orientation: label(u) = reach (or fast), label(v) = non-reach (or slow)
    reach = "1" if c != 1 else "0"
    viol_C = sum(v for key, v in jc.items() if key.split("|")[0] == reach and nonreach(key.split("|")[1]))
    viol_all = sum(v for key, v in d["joint_all"].items() if key.split("|")[0] == reach and nonreach(key.split("|")[1]))
    return {
        "c": c, "k": d["k"], "U": d["U"], "rows": rows, "C": nC,
        "kappa": nC / rows * math.sqrt(d["k"]),
        "u_eq_v_landed": d["u_eq_v"] / max(1, d["landed_both_in_cap"]),
        "landed": d["landed_both_in_cap"] / rows,
        "nu": nu, "pC": pC, "se": se, "ratio": pC / nu if nu else float("nan"),
        "tv": tv, "chi2": chi2, "df": (len(labs) - 1) ** 2,
        "dis_C": dis_C, "dis_prod": dis_prod,
        "a_hat": viol_all / rows, "b_hat": viol_C / rows,
        "sqrtk_a": math.sqrt(d["k"]) * viol_all / rows, "sqrtk_b": math.sqrt(d["k"]) * viol_C / rows,
        "s+": d["sign"]["1"], "s-": d["sign"]["-1"],
        "per_label_ratio": {b: (pv[b] / (d["marg_v_all"].get(b, 0) / rows)) if nC and d["marg_v_all"].get(b) else None
                            for b in labs},
    }


def main() -> None:
    hdr = "c k U rows |C| kappa=|C|sqrtk/rows landed u=v|landed nu pC+-se ratio TV chi2/df disC disProd sqrtk*a sqrtk*b"
    print(hdr)
    for path in sys.argv[1:]:
        for line in open(path):
            s = summarize(json.loads(line))
            print(
                f"{s['c']:>2} {s['k']} {s['U']:>2} {s['rows']} {s['C']} {s['kappa']:.3f} {s['landed']:.3f} "
                f"{s['u_eq_v_landed']:.3f} {s['nu']:.4f} {s['pC']:.4f}+-{s['se']:.4f} {s['ratio']:.3f} "
                f"{s['tv']:.4f} {s['chi2']:.1f}/{s['df']} {s['dis_C']:.3f} {s['dis_prod']:.3f} "
                f"{s['sqrtk_a']:.3f} {s['sqrtk_b']:.3f}"
            )
            if True:
                print("     per-label v ratio C/all:", {b: round(r, 3) for b, r in s["per_label_ratio"].items() if r is not None})


if __name__ == "__main__":
    main()
