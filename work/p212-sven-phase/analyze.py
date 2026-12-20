"""Pandoro212: tables for the n-a41988e335 replay (stdlib only).

Reads out_<w>_<k>.txt from phase212 and compares the lag-window miss counts
with the limit law C[1 - M_A] of the note, on the separate rows.
"""

import math
import re
import sys
from pathlib import Path

HERE = Path(__file__).parent
D = 2 - math.log2(3)
C = math.sqrt(2 * D / math.pi)

# basin densities (basin212, n in [2^26, 2^26+2^22)); rho_non5 for 3x+5 outside 5Z
RHO: dict[str, dict[int, tuple[int, float, float]]] = {
    "p1": {1: (2, 1.0, 1.0)},
    "m1": {1: (1, 0.320701, 0.320701), 5: (3, 0.333843, 0.333843), 17: (11, 0.345456, 0.345456)},
    "p5": {
        1: (3, 0.138859, 0.173573),
        19: (5, 0.500270, 0.625337),
        5: (2, 0.200000, 0.0),
        23: (5, 0.089944, 0.112430),
        187: (27, 0.034650, 0.043313),
        347: (27, 0.036278, 0.045347),
    },
}
RLIST = [1, 2, 3, 4, 5, 10, 11, 12]


def m_naive(w: str, r: int) -> float:
    """Sven's M_A = sum rho_c^2 |A mod l|/l for A = {0..r-1}."""
    return sum(rho**2 * min(r, l) / l for (l, rho, _) in RHO[w].values())


def m_sheet(w: str, r: int) -> float:
    """3x+5 with the 5Z sheet: x in 5Z iff y in 5Z (offset 10)."""
    if w != "p5":
        return m_naive(w, r)
    s = 0.2 * min(r, 2) / 2
    s += 0.8 * sum(r5**2 * min(r, l) / l for c, (l, _, r5) in RHO[w].items() if c != 5)
    return s


def parse(path: Path) -> dict:
    txt = path.read_text()
    out: dict = {"D": {}, "joint": {}, "phase": {}}
    m = re.search(r"N=(\d+) strict=(\d+) sep=(\d+) timeout=(\d+) ovf=(\d+)", txt)
    assert m
    out["N"], out["strict"], out["sep"], out["to"], out["ovf"] = map(int, m.groups())
    out["J"] = list(map(int, re.search(r"Jlist: (.*)", txt).group(1).split()))
    for line in re.findall(r"r=(\d+) D: (.*)", txt):
        r = int(line[0])
        parts = line[1].split()
        fin = list(map(int, parts[: parts.index("inf")]))
        out["D"][r] = (fin, int(parts[parts.index("inf") + 1]), int(parts[parts.index("infsep") + 1]))
    for a, b, al, se in re.findall(r"joint (\d+) (\d+) all (\d+) sep (\d+)", txt):
        out["joint"][(int(a), int(b))] = (int(al), int(se))
    for c, l, rest in re.findall(r"phase (\d+)/(\d+): (.*)", txt):
        out["phase"][int(c)] = list(map(int, rest.split()))
    return out


def main() -> None:
    worlds = sys.argv[1:] or ["p1", "m1", "p5"]
    for w in worlds:
        print(f"\n=== world {w} ===")
        files = sorted(HERE.glob(f"out_{w}_*.txt"), key=lambda p: int(p.stem.split("_")[2]))
        for f in files:
            k = int(f.stem.split("_")[2])
            o = parse(f)
            sc = math.sqrt(k) / 2**k
            sep = o["sep"]
            row = [f"k={k} strict={o['strict']} sep/strict={sep / o['strict']:.4f} s(sep)={sc * sep:.4f} to={o['to']} ovf={o['ovf']}"]
            for r in (1, 2, 3, 4, 12):
                fin, inf, infsep = o["D"][r]
                row.append(f"  r={r}: s(D_inf)={sc * inf:.4f} D_inf/sep={infsep / sep:.4f} pred(1-M)={1 - m_naive(w, r):.4f}"
                           + (f" sheet={1 - m_sheet(w, r):.4f}" if w == "p5" else "")
                           + f"  s(D_5k)={sc * fin[-1]:.4f} s(D_J0)={sc * fin[2]:.4f} limJ0={C * (1 - m_naive(w, r) * 0.146447):.4f}")
            # second differences (3) on the separate rows
            dinf = {r: o["D"][r][2] for r in RLIST}
            sd = []
            for l in (2, 3, 4, 11):
                if l - 1 in dinf and l + 1 in dinf:
                    val = l * (dinf[l - 1] + dinf[l + 1] - 2 * dinf[l]) / sep
                    pred = sum(rho**2 for (ll, rho, _) in RHO[w].values() if ll == l)
                    pred_s = pred if w != "p5" else (0.2 if l == 2 else 0.8 * sum(r5**2 for c, (ll, _, r5) in RHO[w].items() if ll == l and c != 5))
                    sd.append(f"l={l}: {val:.4f} (naive {pred:.4f}" + (f", sheet {pred_s:.4f})" if w == "p5" else ")"))
            row.append("  (3) second differences / sep: " + "; ".join(sd))
            # joint labels on separate rows vs product of marginals
            js = o["joint"]
            tot = sum(v[1] for v in js.values())
            cyc = sorted({a for a, _ in js} | {b for _, b in js})
            mx = {a: sum(v[1] for (p, q), v in js.items() if p == a) / tot for a in cyc}
            my = {b: sum(v[1] for (p, q), v in js.items() if q == b) / tot for b in cyc}
            same = ", ".join(
                f"{c}: {js.get((c, c), (0, 0))[1] / tot:.4f} vs {mx[c] * my[c]:.4f}" for c in cyc
            )
            row.append(f"  sep same-cycle share vs product of sep marginals: {same}")
            for c, ph in o["phase"].items():
                s = sum(ph)
                if s:
                    row.append(f"  phase {c}: n={s} shares " + " ".join(f"{v / s:.3f}" for v in ph[:12]))
            print("\n".join(row))


if __name__ == "__main__":
    main()
