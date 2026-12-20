"""Pandoro202: are triple pattern counts a function of pair counts?  (stdlib, typed)

Input: counts.c / controls.py output (L/S/P/T lines; one count per checkpoint X in argv).
For a binary-label triple (i, j, l) the 2x2x2 table is fixed by the singles p_i, the pairs p_ij
and ONE free number t = p_ijl.  Given the pairs, t lies in the Frechet interval [lo, hi],
lo = max(0, p_ij + p_il - p_i, p_ij + p_jl - p_j, p_il + p_jl - p_l, p_ij+p_il+p_jl-p_i-p_j-p_l+1)
hi = min(p_ij, p_il, p_jl).  u = (t - lo)/(hi - lo) is t's position in that interval.
Tests (all scale-free, in units of hi - lo):
  fixed predictors g(pairs): indep p_i p_j p_l; Kirkwood p_ij p_il p_jl/(p_i p_j p_l);
    maxent (no three-way interaction, odds-ratio product = 1); Gaussian copula (subsample).
  LS: least squares of u on 34 features (degree-2 polynomial in the 6 canonical pair features plus
    the predictors), fitted on even-numbered triples at X_fit, tested on odd-numbered triples at X_test.
  NN: for each test triple, the nearest fit triple in canonical feature space; |u - u_nn| vs distance.
  drift: |u(X_last) - u(X_prev)|, the finite-X fluctuation scale.
Usage: python3 -I analyze.py FILE X1 X2 ... [--copula N] [--json OUT]
"""
from __future__ import annotations

import json
import math
import sys
from statistics import median

Triple = tuple[int, int, int]
DEG = 2  # polynomial degree of the LS design (--deg 3 adds the 56 cubic terms)


def load(path: str) -> dict[tuple[str, int], dict[str, dict]]:
    data: dict[tuple[str, int], dict[str, dict]] = {}
    cur: dict[str, dict] | None = None
    with open(path) as fh:
        for line in fh:
            p = line.split()
            if p[0] == "L":
                cur = {"S": {}, "P": {}, "T": {}}
                data[(p[1], int(p[2]))] = cur
            elif p[0] == "S":
                assert cur is not None
                cur["S"][int(p[1])] = [int(a) for a in p[2:]]
            elif p[0] == "P":
                assert cur is not None
                cur["P"][(int(p[1]), int(p[2]))] = [int(a) for a in p[3:]]
            elif p[0] == "T":
                assert cur is not None
                cur["T"][(int(p[1]), int(p[2]), int(p[3]))] = [int(a) for a in p[4:]]
    return data


def frechet(pi: float, pj: float, pl: float, pij: float, pil: float, pjl: float) -> tuple[float, float]:
    lo = max(0.0, pij + pil - pi, pij + pjl - pj, pil + pjl - pl)
    hi = min(pij, pil, pjl, 1 - pi - pj - pl + pij + pil + pjl)
    return lo, hi


def cells(t: float, pi: float, pj: float, pl: float, pij: float, pil: float, pjl: float) -> list[float]:
    p110, p101, p011 = pij - t, pil - t, pjl - t
    p100, p010, p001 = pi - pij - pil + t, pj - pij - pjl + t, pl - pil - pjl + t
    p000 = 1 - pi - pj - pl + pij + pil + pjl - t
    return [t, p110, p101, p011, p100, p010, p001, p000]


def maxent(pi: float, pj: float, pl: float, pij: float, pil: float, pjl: float, lo: float, hi: float) -> float:
    """t with p111 p100 p010 p001 = p110 p101 p011 p000 (log-linear model without 3-way term)."""
    def g(t: float) -> float:
        c = cells(t, pi, pj, pl, pij, pil, pjl)
        num = c[0] * c[4] * c[5] * c[6]
        den = c[1] * c[2] * c[3] * c[7]
        return num - den  # increasing in t on [lo, hi]
    a, b = lo, hi
    for _ in range(60):
        m = (a + b) / 2
        if g(m) < 0:
            a = m
        else:
            b = m
    return (a + b) / 2


# ---- Gaussian copula -------------------------------------------------------------------------
def gl_nodes(n: int) -> list[tuple[float, float]]:
    out = []
    for i in range(1, n + 1):
        x = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-15:
                break
        out.append((x, 2 / ((1 - x * x) * dp * dp)))
    return out


GL1 = gl_nodes(48)
GL2 = gl_nodes(24)


def phi(z: float) -> float:
    return math.exp(-z * z / 2) / math.sqrt(2 * math.pi)


def sf(z: float) -> float:
    return 0.5 * math.erfc(z / math.sqrt(2))


def isf(p: float) -> float:
    a, b = -10.0, 10.0
    for _ in range(80):
        m = (a + b) / 2
        if sf(m) > p:
            a = m
        else:
            b = m
    return (a + b) / 2


def integ(f, a: float, b: float, nodes: list[tuple[float, float]]) -> float:
    h, c = (b - a) / 2, (a + b) / 2
    return h * sum(w * f(c + h * x) for x, w in nodes)


def biv(h1: float, h2: float, r: float, nodes: list[tuple[float, float]] = GL1) -> float:
    s = math.sqrt(max(1e-300, 1 - r * r))
    a = max(h1, -9.0)
    if a >= 9:
        return 0.0
    return integ(lambda z: phi(z) * sf((h2 - r * z) / s), a, 9.0, nodes)


def solve_rho(h1: float, h2: float, target: float) -> float:
    a, b = -0.9999, 0.9999
    for _ in range(50):
        m = (a + b) / 2
        if biv(h1, h2, m) < target:
            a = m
        else:
            b = m
    return (a + b) / 2


def triv(h: tuple[float, float, float], r12: float, r13: float, r23: float) -> float:
    s2, s3 = math.sqrt(1 - r12 * r12), math.sqrt(1 - r13 * r13)
    den = s2 * s3
    pr = (r23 - r12 * r13) / den
    if abs(pr) >= 1:
        return float("nan")
    a = max(h[0], -9.0)
    return integ(lambda z: phi(z) * biv((h[1] - r12 * z) / s2, (h[2] - r13 * z) / s3, pr, GL2), a, 9.0, GL1)


# ---- linear algebra --------------------------------------------------------------------------
def lstsq(rows: list[list[float]], y: list[float], ridge: float = 1e-9) -> list[float]:
    m = len(rows[0])
    A = [[0.0] * m for _ in range(m)]
    b = [0.0] * m
    for r, v in zip(rows, y):
        for i in range(m):
            ri = r[i]
            b[i] += ri * v
            Ai = A[i]
            for j in range(i, m):
                Ai[j] += ri * r[j]
    for i in range(m):
        for j in range(i):
            A[i][j] = A[j][i]
        A[i][i] += ridge * (1 + A[i][i])
    for c in range(m):
        piv = max(range(c, m), key=lambda i: abs(A[i][c]))
        A[c], A[piv] = A[piv], A[c]
        b[c], b[piv] = b[piv], b[c]
        for i in range(c + 1, m):
            f = A[i][c] / A[c][c]
            if f:
                for j in range(c, m):
                    A[i][j] -= f * A[c][j]
                b[i] -= f * b[c]
    x = [0.0] * m
    for i in range(m - 1, -1, -1):
        x[i] = (b[i] - sum(A[i][j] * x[j] for j in range(i + 1, m))) / A[i][i]
    return x


def rms(v: list[float]) -> float:
    return math.sqrt(sum(a * a for a in v) / len(v)) if v else float("nan")


# ---- per (label, k) ----------------------------------------------------------------------------
def analyse(block: dict[str, dict], cps: list[int], ncop: int) -> dict:
    S, P, T = block["S"], block["P"], block["T"]
    nX = len(cps)

    def feats(tr: Triple, xi: int) -> tuple[list[float], float] | None:
        X = cps[xi]
        i, j, l = tr
        pi, pj, pl = S[i][xi] / X, S[j][xi] / X, S[l][xi] / X
        pij, pil, pjl = P[(i, j)][xi] / X, P[(i, l)][xi] / X, P[(j, l)][xi] / X
        return [pi, pj, pl, pij, pil, pjl], T[tr][xi] / X

    # identical columns (equal on all n <= X_last: p_ij = p_i = p_j) collapse to one class;
    # keep one triple per class triple, drop triples with a repeated class
    last = nX - 1
    rep: dict[int, int] = {}
    for i in sorted(S):
        rep[i] = i
        for j in sorted(S):
            if j >= i:
                break
            if rep[j] == j and P[(j, i)][last] == S[i][last] == S[j][last]:
                rep[i] = j
                break
    seen: set[Triple] = set()
    rec: list[dict] = []
    ndeg = ndup = 0
    for idx, tr in enumerate(sorted(T)):
        key = tuple(sorted({rep[a] for a in tr}))
        if len(key) < 3 or key in seen:
            ndup += 1
            continue
        seen.add(key)  # type: ignore[arg-type]
        per = []
        ok = True
        for xi in range(nX):
            f, t = feats(tr, xi)
            lo, hi = frechet(*f)
            if (hi - lo) * cps[xi] < 20:  # pair data (almost) determine t: no free parameter
                ok = False
                break
            u = (t - lo) / (hi - lo)
            ind = f[0] * f[1] * f[2]
            kir = f[3] * f[4] * f[5] / ind if ind > 0 else float("nan")
            me = maxent(*f, lo, hi)
            per.append({"f": f, "t": t, "lo": lo, "hi": hi, "u": u,
                        "g": {"indep": (ind - lo) / (hi - lo), "kirkwood": (kir - lo) / (hi - lo),
                              "maxent": (me - lo) / (hi - lo)}})
        if not ok:
            ndeg += 1
            continue
        rec.append({"tr": tr, "idx": idx, "per": per})
    out: dict = {"ntriples": len(T), "degenerate": ndeg, "duplicate": ndup, "used": len(rec),
                 "classes": len(set(rep.values())), "columns": len(S)}
    if len(rec) < 20:
        return out
    us = [r["per"][last]["u"] for r in rec]
    mu = sum(us) / len(us)
    out["sd_u"] = rms([a - mu for a in us])
    out["drift"] = rms([r["per"][last]["u"] - r["per"][last - 1]["u"] for r in rec])
    for name in ("indep", "kirkwood", "maxent"):
        out[f"res_{name}"] = [rms([r["per"][xi]["u"] - r["per"][xi]["g"][name] for r in rec
                                   if not math.isnan(r["per"][xi]["g"][name])]) for xi in range(nX)]
    # maxent residual in density units at each X (does it decay with X?)
    out["res_maxent_density"] = [rms([r["per"][xi]["t"] - (r["per"][xi]["lo"] + r["per"][xi]["g"]["maxent"]
                                      * (r["per"][xi]["hi"] - r["per"][xi]["lo"])) for r in rec]) for xi in range(nX)]
    out["drift_density"] = rms([r["per"][last]["t"] - r["per"][last - 1]["t"] for r in rec])

    # canonical feature vector: vertices sorted by single density, edges = opposite pairs
    def canon(f: list[float]) -> list[float]:
        v = sorted([(f[0], f[5]), (f[1], f[4]), (f[2], f[3])])
        return [v[0][0], v[1][0], v[2][0], v[0][1], v[1][1], v[2][1]]

    def design(pr: dict) -> list[float]:
        c = canon(pr["f"])
        row = [1.0] + c
        for a in range(6):
            for b in range(a, 6):
                row.append(c[a] * c[b])
                if DEG >= 3:
                    for e in range(b, 6):
                        row.append(c[a] * c[b] * c[e])
        g = pr["g"]
        row += [g["indep"] if not math.isnan(g["indep"]) else 0.0,
                g["kirkwood"] if not math.isnan(g["kirkwood"]) else 0.0, g["maxent"],
                g["maxent"] ** 2, (pr["hi"] - pr["lo"])]
        return row

    xf, xt = nX - 2, nX - 1
    out["noise_u"] = rms([math.sqrt(r["per"][last]["t"] * (1 - r["per"][last]["t"]) / cps[last])
                          / (r["per"][last]["hi"] - r["per"][last]["lo"]) for r in rec])
    out["width_med"] = median(r["per"][last]["hi"] - r["per"][last]["lo"] for r in rec)
    for xf_ in range(nX - 1):  # fit at X_xf_, test at X_last (wider extrapolation in X)
        fitr = [r for r in rec if r["idx"] % 2 == 0]
        tst = [r for r in rec if r["idx"] % 2 == 1]
        if len(fitr) > 60 and len(tst) > 20:
            bb = lstsq([design(r["per"][xf_]) for r in fitr], [r["per"][xf_]["u"] for r in fitr])
            out[f"ls_same_X{cps[xf_]}"] = rms([r["per"][xf_]["u"] - sum(a * b for a, b in zip(bb, design(r["per"][xf_])))
                                             for r in tst])
            out[f"ls_out_from_X{cps[xf_]}"] = rms([r["per"][xt]["u"] - sum(a * b for a, b in zip(bb, design(r["per"][xt])))
                                                for r in tst])
    out["_beta_last"] = lstsq([design(r["per"][last]) for r in rec if r["idx"] % 2 == 0],
                              [r["per"][last]["u"] for r in rec if r["idx"] % 2 == 0]) if len(rec) > 120 else None
    block["_rec"] = rec
    block["_design"] = design
    fit = [r for r in rec if r["idx"] % 2 == 0]
    test = [r for r in rec if r["idx"] % 2 == 1]
    if len(fit) > 60 and len(test) > 20:
        beta = lstsq([design(r["per"][xf]) for r in fit], [r["per"][xf]["u"] for r in fit])
        res = [r["per"][xt]["u"] - sum(a * b for a, b in zip(beta, design(r["per"][xt]))) for r in test]
        ins = [r["per"][xf]["u"] - sum(a * b for a, b in zip(beta, design(r["per"][xf]))) for r in fit]
        tmu = sum(r["per"][xt]["u"] for r in test) / len(test)
        out["ls_in"] = rms(ins)
        out["ls_out"] = rms(res)
        out["ls_unexplained"] = (rms(res) / rms([r["per"][xt]["u"] - tmu for r in test])) ** 2
        ares = sorted(abs(a) for a in res)
        out["ls_out_q"] = [ares[int(q * (len(ares) - 1))] for q in (0.5, 0.9, 0.99)]
        # nearest neighbour (approximate: window of 400 in the order of the canonical feature sum)
        fc = sorted(((sum(canon(r["per"][xt]["f"])), canon(r["per"][xt]["f"]), r["per"][xt]["u"], r["tr"])
                     for r in fit), key=lambda z: z[0])
        keys = [z[0] for z in fc]
        import bisect
        pairs = []
        for r in test:
            c = canon(r["per"][xt]["f"])
            s = sum(c)
            pos = bisect.bisect_left(keys, s)
            best = None
            for z in fc[max(0, pos - 200): pos + 200]:
                dist = math.sqrt(sum((a - b) ** 2 for a, b in zip(c, z[1])))
                if best is None or dist < best[0]:
                    best = (dist, z)
            assert best is not None
            scale = r["per"][xt]["hi"] - r["per"][xt]["lo"]
            pairs.append((best[0] / scale, abs(r["per"][xt]["u"] - best[1][2]), r["tr"], best[1][3]))
        pairs.sort()
        close = pairs[: max(5, len(pairs) // 10)]
        out["nn_close_dist_med"] = median(p[0] for p in close)
        out["nn_close_du_med"] = median(p[1] for p in close)
        out["nn_close_du_rms"] = rms([p[1] for p in close])
        wit = max(close, key=lambda p: p[1] - 3 * p[0])
        out["nn_witness"] = {"triples": [list(wit[2]), list(wit[3])], "dist_rel": wit[0], "du": wit[1]}
    if ncop:
        sub = rec[:: max(1, len(rec) // ncop)][:ncop]
        cache: dict[tuple[int, int], float] = {}
        hs: dict[int, float] = {}
        res = []
        X = cps[last]
        for r in sub:
            i, j, l = r["tr"]
            pr = r["per"][last]
            for a in (i, j, l):
                if a not in hs:
                    hs[a] = isf(S[a][last] / X)
            for a, b in ((i, j), (i, l), (j, l)):
                if (a, b) not in cache:
                    cache[(a, b)] = solve_rho(hs[a], hs[b], P[(a, b)][last] / X)
            g = triv((hs[i], hs[j], hs[l]), cache[(i, j)], cache[(i, l)], cache[(j, l)])
            if not math.isnan(g):
                res.append(pr["u"] - (g - pr["lo"]) / (pr["hi"] - pr["lo"]))
        out["res_copula"] = rms(res)
        out["copula_n"] = len(res)
    return out


def main() -> None:
    args = sys.argv[1:]
    ncop = 0
    jout = None
    if "--copula" in args:
        i = args.index("--copula")
        ncop = int(args[i + 1])
        del args[i: i + 2]
    if "--deg" in args:
        global DEG
        i = args.index("--deg")
        DEG = int(args[i + 1])
        del args[i: i + 2]
    if "--json" in args:
        i = args.index("--json")
        jout = args[i + 1]
        del args[i: i + 2]
    path, cps = args[0], [int(a) for a in args[1:]]
    data = load(path)
    allout = {}
    print("label k | used/deg | sd_u drift | res(u) indep kirk maxent [copula] at X_last | maxent res density per X"
          " | LS in/out unexpl | NN close: dist du")
    for (name, k), block in data.items():
        o = analyse(block, cps, ncop)
        allout[f"{name} k={k}"] = o
        if "sd_u" not in o:
            print(f"{name} k={k} | used {o['used']} deg {o['degenerate']} (too few free triples)")
            continue
        cop = f" {o['res_copula']:.3f}" if "res_copula" in o else ""
        dens = " ".join(f"{a:.2e}" for a in o["res_maxent_density"])
        ls = (f"{o['ls_in']:.3f}/{o['ls_out']:.3f} {o['ls_unexplained']:.2f}" if "ls_out" in o else "-")
        nn = (f"{o['nn_close_dist_med']:.3f} {o['nn_close_du_med']:.3f} rms {o['nn_close_du_rms']:.3f}" if "nn_close_du_med" in o else "-")
        print(f"{name} k={k} | {o['classes']}/{o['columns']} cols {o['used']}/{o['degenerate']}/{o['duplicate']} | {o['sd_u']:.3f} {o['drift']:.4f} | "
              f"{o['res_indep'][-1]:.3f} {o['res_kirkwood'][-1]:.3f} {o['res_maxent'][-1]:.3f}{cop} | {dens} "
              f"(drift {o['drift_density']:.1e}) | {ls} | {nn} | noise_u {o.get('noise_u', 0):.4f} width {o.get('width_med', 0):.3f} | "
              + "from " + " ".join(f"{v:.4f}" for kk, v in o.items() if kk.startswith("ls_out_from_X"))
              + " | same " + " ".join(f"{v:.4f}" for kk, v in o.items() if kk.startswith("ls_same_X")), flush=True)
    # cross-k: fit on k = kmin.. at X_last, test on the other k of the same label
    names = sorted({n for n, _ in data})
    for name in names:
        ks = sorted(k for n, k in data if n == name)
        for kf in ks:
            bl = data[(name, kf)]
            beta = allout[f"{name} k={kf}"].get("_beta_last")
            if beta is None:
                continue
            row = []
            for kt in ks:
                bt = data[(name, kt)]
                if kt == kf or "_rec" not in bt:
                    continue
                rec = [r for r in bt["_rec"] if r["idx"] % 2 == 1]
                des = bt["_design"]
                row.append(f"k{kt}:{rms([r['per'][-1]['u'] - sum(a * b for a, b in zip(beta, des(r['per'][-1]))) for r in rec]):.3f}")
            print(f"cross-k {name} fit k={kf} at X_last -> " + " ".join(row))
    for o in allout.values():
        o.pop("_beta_last", None)
    if jout:
        with open(jout, "w") as fh:
            json.dump(allout, fh, indent=1)


if __name__ == "__main__":
    main()
