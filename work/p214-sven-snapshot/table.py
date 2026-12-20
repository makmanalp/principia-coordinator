"""Pandoro214: tables from all.txt (output of snap.c). Usage: python3 -I table.py all.txt"""

import math
import re
import sys


def main() -> None:
    rows = []
    for line in open(sys.argv[1]):
        d = dict(re.findall(r"(\w+)=([-+\d.]+)", line))
        rows.append(d)
    print("| world | k | J | H | sE | sG | s(G\\E) | s(E\\G) | sSym | Sym/E | sG non-cycle | main parts of the difference |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    names = {("1", "0"): "3x+1", ("-1", "0"): "3x−1", ("5", "0"): "3x+5", ("1", "7"): "+1 gate 7", ("1", "5"): "+1 gate 5"}
    for d in rows:
        k = int(d["k"])
        sk = math.sqrt(k) / 2**k
        w = names[(d["b"].lstrip("+"), d["gate"])]
        E, G, GnE, EnG = (int(d[x]) for x in ("E", "G", "GnotE", "EnotG"))
        parts = (
            f"G\\E: lateY {d['lateY']}, cyc {d['rep']}; "
            f"E\\G: x in tgt {d['xInTgtByJ']}, onCyc {d['xOnCyc']}, preCyc {d['xPreCyc']}, transit {d['xTransitToTgt']}"
        )
        print(
            f"| {w} | {k} | {d['J']} | {d['Heff']} | {sk * E:.4f} | {sk * G:.4f} | {sk * GnE:.4f} | {sk * EnG:.4f} | "
            f"{sk * (GnE + EnG):.4f} | {(GnE + EnG) / max(E, 1):.3f} | {float(d['sG_noncyc']):.4f} | {parts} |"
        )
    print()
    print("| world | k | Gpl (planted in G) | Ppos | Ppos in G | sPpos | yhit | xhigh_a | xpl_a | mod3 |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for d in rows:
        if d["gate"] != "0" or d["b"] == "+1":
            w = names[(d["b"].lstrip("+"), d["gate"])]
            print(f"| {w} | {d['k']} | {d['Gpl']} | {d['Ppos']} | {d['PposInG']} | {d['sPpos']} | {d['yhit']} | {d['xhigh_a']} | {d['xpl_a']} | {d['mod3']} |")


if __name__ == "__main__":
    main()
