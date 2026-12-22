"""Q(k,b,eps) tables from qnv.c / qref.py profiles in out/.

Q = sum_{r=ceil(eps b)}^{b-1} D[r] / sqrt(b k), D[r] = E_x|M_r(x)-M_{r+1}(x)|.
Also the Cauchy-Schwarz/Pythagoras ceiling C = sqrt((b-a)/b) * sqrt(sum_{r=a}^{b-1} V[r] / k) >= Q
(proved, paper: Q <= C always; a violation would be a bug).
Usage: python3 -I ana.py            (prints all tables)
"""

import glob
import math
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "out")


def read_exh(path: str) -> tuple[list[float], list[float], float]:
    D: dict[int, float] = {}
    V: dict[int, float] = {}
    var = float("nan")
    for line in open(path):
        p = line.split()
        if p and p[0] == "prof":
            D[int(p[1])] = float(p[2])
            V[int(p[1])] = float(p[3])
        elif "varJ" in line:
            var = float(p[p.index("varJ") + 1])
    n = len(D)
    return [D[r] for r in range(n)], [V[r] for r in range(n)], var


def read_ref(path: str) -> tuple[list[float], list[float], float]:
    D: list[float] = []
    V: list[float] = []
    var = float("nan")
    for line in open(path):
        if line.startswith("#"):
            var = float(grab(r"varJ=([0-9.]+)", line))
            continue
        p = line.split()
        D.append(float(p[1]))
        V.append(float(p[2]))
    return D, V, var


def read_samp(path: str) -> tuple[list[list[float]], list[list[float]], float]:
    Ds: list[list[float]] = []
    Vs: list[list[float]] = []
    var = float("nan")
    for line in open(path):
        p = line.split()
        if p and p[0] == "batch":
            i, j = p.index("D"), p.index("V")
            Ds.append([float(z) for z in p[i + 1 : j]])
            Vs.append([float(z) for z in p[j + 1 :]])
        elif "varJ" in line:
            var = float(p[p.index("varJ") + 1])
    return Ds, Vs, var


def qval(D: list[float], k: float, b: int, eps: float) -> float:
    a = math.ceil(eps * b)
    return sum(D[a:b]) / math.sqrt(b * k)


def ceil_cs(V: list[float], k: float, b: int, eps: float) -> float:
    a = math.ceil(eps * b)
    return math.sqrt((b - a) / b) * math.sqrt(sum(V[a:b]) / k)


def schedules(k: int, bmax: int) -> list[tuple[str, int]]:
    out = [("k^.5", round(k**0.5)), ("k^.75", round(k**0.75)), ("k/4", round(k / 4))]
    return [(n, b) for n, b in out if 2 <= b <= bmax]


WORLDS = ["c", "p5", "e20", "m"]


def grab(pat: str, text: str) -> str:
    m = re.search(pat, text)
    assert m is not None, (pat, text)
    return m.group(1)


def main() -> None:
    print("## exhaustive (every x in [2^k,2^(k+1)))")
    print("world k varJ/k | sched b eps Q  CS-ceiling")
    for w in WORLDS:
        for path in sorted(
            glob.glob(f"{OUT}/exh_{w}_k*.txt"),
            key=lambda s: int(grab(r"_k(\d+)", s)),
        ):
            k = int(grab(r"_k(\d+)", path))
            D, V, var = read_exh(path)
            for name, b in schedules(k, len(D)):
                for eps in (0.25, 0.5):
                    q, c = qval(D, k, b, eps), ceil_cs(V, k, b, eps)
                    assert q <= c + 1e-9, (w, k, b, eps, q, c)
                    print(f"{w} {k} {var / k:.3f} | {name} {b} {eps} {q:.4f} {c:.4f}")
            print(
                f"{w} {k} profile D[r] r=0,2,4,8,12,16,20: "
                + " ".join(
                    f"{D[r]:.3f}" for r in (0, 2, 4, 8, 12, 16, 20) if r < len(D)
                )
            )
    print("## sampled (aligned blocks of 2^B, exact inside; +- = s.e. over 20 batches)")
    for path in sorted(glob.glob(f"{OUT}/samp_*.txt")):
        m = re.search(r"samp_(\w+?)_k(\d+)_B(\d+)", path)
        if not m:
            continue
        w, k = m.group(1), int(m.group(2))
        Ds, Vs, var = read_samp(path)
        if len(Ds) < 2:
            continue
        nb = len(Ds)
        Dm = [sum(d[r] for d in Ds) / nb for r in range(len(Ds[0]))]
        for name, b in schedules(k, len(Ds[0])):
            for eps in (0.25, 0.5):
                qs = [qval(d, k, b, eps) for d in Ds]
                mu = sum(qs) / nb
                se = math.sqrt(sum((x - mu) ** 2 for x in qs) / (nb - 1) / nb)
                print(
                    f"{w} {k} B{m.group(3)} {var / k:.3f} | {name} {b} {eps} {mu:.4f} +- {se:.4f}"
                )
        print(
            f"{w} {k} profile D[r] r=0,2,4,8,12,16,19: "
            + " ".join(f"{Dm[r]:.3f}" for r in (0, 2, 4, 8, 12, 16, 19) if r < len(Dm))
        )
    p = f"{OUT}/ref_cp_N20.txt"
    if os.path.exists(p):
        D, V, var = read_ref(p)
        N = 20
        print(
            f"## complete binary period, J_N on residues mod 2^N, N={N}, varJ={var} (= N/4); k_eff = N/64"
        )
        for b in (4, 8, 12, 16, 20):
            for eps in (0.0, 0.25, 0.5):
                a = math.ceil(eps * b)
                q = sum(D[a:b]) / math.sqrt(b * N / 64)
                print(
                    f"cp b={b} eps={eps} Q={q:.4f}  bound 4*sqrt((b-a)/b)={4 * math.sqrt((b - a) / b):.4f}"
                )


if __name__ == "__main__":
    main()


def window_table() -> None:
    """Unnormalized window variation W = sum_{r=b/2}^{b-1} D[r] at fixed b, as k grows, all sources."""
    print(
        "## fixed-b window variation W(k,b) = sum_{r=b/2}^{b-1} D[r]  (Q = W/sqrt(bk)); sampled s.e. in ()"
    )
    for w in WORLDS:
        for b in (8, 12):
            row = []
            for path in glob.glob(f"{OUT}/exh_{w}_k*.txt") + glob.glob(
                f"{OUT}/samp_{w}_k*_B*.txt"
            ):
                k = int(grab(r"_k(\d+)", path))
                if "exh" in path:
                    D, _, _ = read_exh(path)
                    if len(D) >= b:
                        row.append((k, sum(D[b // 2 : b]), 0.0, "x"))
                else:
                    Ds, _, var = read_samp(path)
                    if len(Ds) >= 2 and len(Ds[0]) >= b and not math.isnan(var):
                        ws = [sum(d[b // 2 : b]) for d in Ds]
                        mu = sum(ws) / len(ws)
                        se = math.sqrt(
                            sum((z - mu) ** 2 for z in ws) / (len(ws) - 1) / len(ws)
                        )
                        row.append((k, mu, se, "s"))
            row.sort()
            print(
                f"{w} b={b}: "
                + "  ".join(
                    f"k{k}:{m:.3f}" + (f"({s:.3f})" if t == "s" else "")
                    for k, m, s, t in row
                )
            )


if __name__ == "__main__":
    window_table()
