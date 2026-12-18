"""./p affine pairs: complete pruned census of callers whose two arms D and 9D-1 meet a given pair of heads.

Map T(2u)=u, T(2u+1)=3u+2.  Source line S(k) = S0 + S1 k (optionally k = R + M w), clock K: T^K S = x(w) = X0 + X1 w and
T^K(9S-1) = y = 3^TB x - G.  A caller D(w) = D0 + D1 w (affine in w, same line) has T^k D = x, T^k(9D-1) = y (straight)
or T^k D = y, T^k(9D-1) = x (crossed) at some clock k.  Backward DFS from the heads under the pair law
3^al m = 3^be n - g (start (0,TB,G), leaf (0,2,1) means m = 9n-1), with the rigorous |g| prune of Dingus106's pairdfs.c
and Pandoro107's pair95.c (see pairs.c).  Whole line only (no trit fixing: a sub-line is chosen with `sub`).
Budget: the search stops after `budget` nodes and reports nodes, frontier (pending subtrees) and per-branch status;
without a budget hit the census is complete for every caller with clock <= max_clock and price <= bound.
C core (pairs.c, compiled on demand like forest.c) with a pure-Python twin that gives identical output."""
from __future__ import annotations

import json
import hashlib
import os
import random
import shutil
import subprocess
from math import log2
from pathlib import Path

from . import forest

C_SRC = Path(__file__).with_name("pairs.c")
LG3 = 1.5849625007211562


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def Tk(n, k):
    for _ in range(k):
        n = T(n)
    return n


def fwd(a, b, k):
    """T^k on the form a + b w: (a', b', odd steps), None if a parity is not constant in w"""
    o = 0
    for _ in range(k):
        if b % 2:
            return None
        if a % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = (3 * a + 1) // 2, 3 * b // 2
            o += 1
    return a, b, o


def v3(n):
    e = 0
    while n % 3 == 0:
        n //= 3
        e += 1
    return e


class Source:
    """heads of the source line: x = X0 + X1 w, y = 3^TB x - G, with J0 = v3(X1), PR0 = log2(X1/S1)."""

    def __init__(self, S0, S1, K, sub=(0, 1)):
        R, M = sub
        self.base = (S0, S1)
        self.S0, self.S1, self.K, self.sub = S0 + S1 * R, S1 * M, K, (R, M)
        fx = fwd(self.S0, self.S1, K)
        fy = fwd(9 * self.S0 - 1, 9 * self.S1, K)
        if fx is None or fy is None:
            raise ValueError("source parity is not constant on the line for clock %d (need 2^K | slope)" % K)
        self.X0, self.X1, self.OS = fx
        self.Y0, self.Y1, _ = fy
        if self.Y1 % self.X1 or self.Y1 // self.X1 < 1:
            raise ValueError("y slope is not 3^TB times x slope")
        q = self.Y1 // self.X1
        self.TB = v3(q)
        if 3 ** self.TB != q:
            raise ValueError("y slope / x slope = %d is not a power of 3" % q)
        self.G = q * self.X0 - self.Y0
        self.J0 = v3(self.X1)
        self.PR0 = log2(self.X1 / self.S1)
        if self.J0 > 60 or self.J0 < 2:
            raise ValueError("3-adic valuation of the head slope must be in 2..60 (got %d)" % self.J0)

    def header(self):
        return "# source S0=%d S1=%d K=%d sub=%d,%d" % (*self.base, self.K, *self.sub)


# ------------------------------------------------------------------ pure Python twin of pairs.c

def _py_search(src, mode, kmax, F, omax_drop, budget, res):
    resb, r2, r3b, r3 = res
    J0, TB, G = src.J0, src.TB, src.G
    omax = J0 - (2 if mode else 0) - omax_drop
    p3 = [3 ** i for i in range(81)]
    st = dict(nodes=0, leaves=0, maxk=0, capped=0, frontier=0, stop=False)
    out, top = [], []
    word = []

    def ok3(A, j, q, r):
        return q <= 60 and j >= q and (A - r) % p3[q] == 0

    def rec(A, B, k, o, j, al, be, g, depth):
        if st["stop"] or (budget and st["nodes"] >= budget):
            st["stop"] = True
            return 1
        st["nodes"] += 1
        st["maxk"] = max(st["maxk"], k)
        pr = k + src.PR0 - o * LG3 - (2 * LG3 if mode else 0)
        if pr - (LG3 - 1) * (omax - o) > F + 0.01:
            return 0
        if al == 0 and be == 2 and g == 1 and k > 0 and pr <= F + 0.01:
            ok = True
            if resb:
                d = (A + 1) // 9 if mode else A
                ok = k >= resb and d % (1 << resb) == r2
            if ok and r3b:
                ok = j - (2 if mode else 0) >= r3b and (not mode or (A + 1) % 9 == 0) and ((A + 1) // 9 if mode else A) % p3[r3b] == r3
            if ok:
                st["leaves"] += 1
                out.append(("X" if mode else "S", k, o, "".join(word[:k])))
        if k == kmax:
            st["capped"] += 1
            return 0
        kids = []
        for pw in (0, 1):
            if pw == 0:
                cA, cB, cj, co = 2 * A, 2 * B, j, o
            else:
                if o >= omax or not ok3(A, j, 1, 2):
                    continue
                cA, cB, cj, co = (2 * A - 1) // 3, 2 * B // 3, j - 1, o + 1
            for pp in (0, 1):
                pn, pm = (pw, pp) if mode == 0 else (pp, pw)
                if not pn and not pm:
                    a2, b2, h = al, be, 2 * g
                elif not pn and pm:
                    if al >= 1 or be == 0:
                        a2, b2, h = al + 1, be, 2 * g + p3[al]
                    else:
                        t = 2 * g + 1
                        if t % 3:
                            continue
                        a2, b2, h = 0, be - 1, t // 3
                    if not h & 1:
                        continue
                elif pn and not pm:
                    if al == 0:
                        a2, b2, h = 0, be + 1, 2 * g - p3[be]
                    else:
                        t = 2 * g - 1
                        if t % 3:
                            continue
                        a2, b2, h = al - 1, 0, t // 3
                    if not h & 1:
                        continue
                else:
                    t = 2 * g - p3[be] + p3[al]
                    if t % 3:
                        continue
                    a2, b2, h = al, be, t // 3
                    if h & 1:
                        continue
                if a2 > 60 or b2 > 60:
                    continue
                Rw = omax - co
                if mode == 0:
                    Rn = Rw
                    Rm = Rn + (b2 - a2 - 2)
                else:
                    Rm = Rw
                    Rn = Rm - (b2 - a2 - 2)
                if Rn < 0 or Rm < 0 or Rn > 190 or Rm > 190:
                    continue
                if abs(h) > 1.5 * (float(p3[b2]) * 1.5 ** Rn + float(p3[a2]) * 1.5 ** Rm) + 4.0:
                    continue
                if mode == 0:
                    if a2 >= 1 and not ok3(cA, cj, a2, h):
                        continue
                elif b2 >= 1 and not ok3(cA, cj, b2, -h):
                    continue
                kids.append((pw, pp, cA, cB, k + 1, co, cj, a2, b2, h))
        if depth == 0:
            top.extend({"pw": kd[0], "pp": kd[1], "status": "untouched"} for kd in kids)
        for i, kd in enumerate(kids):
            word[k:] = [str(kd[0])]
            r = rec(kd[2], kd[3], kd[4], kd[5], kd[6], kd[7], kd[8], kd[9], depth + 1)
            if depth == 0:
                top[i]["status"] = "finished" if r == 0 else "untouched" if r == 1 else "partial"
            if r:
                st["frontier"] += (1 if r == 1 else 0) + len(kids) - i - 1
                return 2
        return 0

    r = rec(src.X0, src.X1, 0, 0, J0, 0, TB, G, 0) if mode == 0 else rec(src.X0, src.X1, 0, 0, J0, TB, 0, -G, 0)
    if r == 1:
        st["frontier"] += 1
    return out, dict(nodes=st["nodes"], callers=st["leaves"], deepest_clock=st["maxk"], cut_at_K=st["capped"],
                     budget_hit=int(st["stop"]), frontier=st["frontier"], top=top)


# ------------------------------------------------------------------ C engine

def compile_c(force=False):
    src = C_SRC.read_bytes()
    exe = forest.cache_dir() / ("pairs-%s" % hashlib.sha256(src).hexdigest()[:12])
    if exe.exists() and not force:
        return exe
    cc = shutil.which(os.environ.get("CC", "cc"))
    if not cc:
        return None
    exe.parent.mkdir(parents=True, exist_ok=True)
    tmp = exe.with_suffix(".tmp%d" % os.getpid())
    r = subprocess.run([cc, "-O2", "-o", str(tmp), str(C_SRC)], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("cc failed: " + r.stderr[-2000:])
    os.replace(tmp, exe)
    return exe


def _c_search(exe, src, mode, kmax, F, omax_drop, budget, res):
    resb, r2, r3b, r3 = res
    args = [str(exe), str(mode), str(kmax), repr(F), str(src.X0 % 2 ** 64), str(src.X0 % 3 ** 80), str(src.J0),
            str(src.G), str(src.TB), repr(src.PR0), str(omax_drop), str(budget), str(resb), str(r2), str(r3b), str(r3)]
    r = subprocess.run(args, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError("pairs core failed: " + r.stderr[-500:])
    out = []
    for ln in r.stdout.splitlines():
        t = ln.split()
        out.append((t[0], int(t[1]), int(t[2]), t[3] if len(t) > 3 else ""))
    return out, json.loads(r.stderr.strip().splitlines()[-1])


# ------------------------------------------------------------------ callers, census, replay

def build_D(src, kind, word):
    """exact D(w) = (D0, D1) from the back-step word (word[i] = parity of back-step i of the arm reaching x)"""
    A, B = src.X0, src.X1
    for p in word:
        if p == "1":
            if (2 * A - 1) % 3 or (2 * B) % 3:
                raise ValueError("odd back-step not integral")
            A, B = (2 * A - 1) // 3, 2 * B // 3
        else:
            A, B = 2 * A, 2 * B
    if kind == "X":
        if (A + 1) % 9 or B % 9:
            raise ValueError("crossed: 9D-1 form not = 8 mod 9")
        A, B = (A + 1) // 9, B // 9
    return A, B


def fmt_slope(D1):
    e2 = (D1 & -D1).bit_length() - 1
    r = D1 >> e2
    e3 = v3(r)
    r //= 3 ** e3
    return "2^%d*3^%d" % (e2, e3) if r == 1 else str(D1)


def census(src, bound_log2, kmax, budget=0, residue=(0, 0, 0, 0), engine="auto", kinds=("S", "X"), omax_drop=0):
    """run both orientations; returns (rows, summary).  rows: dicts with kind, clock, odd, word, D0, D1, r0, r1."""
    exe = None
    if engine in ("auto", "c"):
        exe = compile_c()
        if exe is None and engine == "c":
            raise RuntimeError("no C compiler")
    rows, parts, left = [], {}, budget
    for kind in kinds:
        mode = 1 if kind == "X" else 0
        b = left if budget else 0
        if budget and left <= 0:
            parts[kind] = dict(nodes=0, callers=0, deepest_clock=0, cut_at_K=0, budget_hit=1, frontier=1, top=[], not_started=True)
            continue
        fn = (lambda *a: _c_search(exe, *a)) if exe else _py_search
        out, sm = fn(src, mode, kmax, bound_log2, omax_drop, b, residue)
        if budget:
            left -= sm["nodes"]
        parts[kind] = sm
        for k_, K, o, w in out:
            D0, D1 = build_D(src, k_, w)
            r0, r1 = log2(D0 / src.S0), log2(D1 / src.S1)
            if r1 > bound_log2 + 1e-9:
                continue
            rows.append(dict(kind=k_, clock=K, odd=o, word=w, D0=D0, D1=D1, r0=r0, r1=r1))
    rows.sort(key=lambda r: (r["clock"], r["kind"], r["word"]))
    complete = not any(p["budget_hit"] for p in parts.values())
    summary = dict(engine="c" if exe else "python", source=dict(S0=src.S0, S1=src.S1, K=src.K, sub=list(src.sub), X0=src.X0, X1=src.X1,
                   TB=src.TB, G=src.G, J0=src.J0, odd_steps=src.OS), bound_log2=bound_log2, max_clock=kmax, residue=list(residue),
                   node_budget=budget, callers=len(rows), complete=complete, by_orientation=parts,
                   coverage=("complete for every caller with clock <= %d and log2(D1/S1) <= %g" % (kmax, bound_log2)) if complete else
                   "PARTIAL: node budget hit; nodes explored %d, pending subtrees (frontier) %d; callers listed are a subset" % (
                       sum(p["nodes"] for p in parts.values()), sum(p["frontier"] for p in parts.values())))
    return rows, summary


TSV_COLS = "kind\tclock\todd\tD0\tD1\tD1_form\tlog2_D0_S0\tlog2_D1_S1\tword"


def write_tsv(path, src, rows, summary):
    with open(path, "w") as f:
        f.write(src.header() + "\n")
        f.write("# summary %s\n" % json.dumps(summary, sort_keys=True))
        f.write(TSV_COLS + "\n")
        for r in rows:
            f.write("%s\t%d\t%d\t%d\t%d\t%s\t%.4f\t%.4f\t%s\n" % (r["kind"], r["clock"], r["odd"], r["D0"], r["D1"], fmt_slope(r["D1"]),
                                                                 r["r0"], r["r1"], r["word"]))


def read_tsv(path):
    src, rows = None, []
    with open(path) as fh:
        for ln in fh:
            ln = ln.rstrip("\n")
            if ln.startswith("# source"):
                kv = dict(p.split("=") for p in ln.split()[2:])
                R, M = (int(x) for x in kv["sub"].split(","))
                src = Source(int(kv["S0"]), int(kv["S1"]), int(kv["K"]), (R, M))
            elif ln and not ln.startswith("#") and not ln.startswith("kind\t"):
                t = ln.split("\t")
                rows.append(dict(kind=t[0], clock=int(t[1]), odd=int(t[2]), D0=int(t[3]), D1=int(t[4]), word=t[8] if len(t) > 8 else ""))
    return src, rows


def check_caller(src, kind, K, D0, D1, rng, samples=20):
    """(identity ok as affine forms in w, number of random big w where the exact integers meet)"""
    x0, x1, y0, y1 = src.X0, src.X1, src.Y0, src.Y1
    f1, f2 = fwd(D0, D1, K), fwd(9 * D0 - 1, 9 * D1, K)
    want = ((x0, x1), (y0, y1)) if kind == "S" else ((y0, y1), (x0, x1))
    ident = f1 is not None and f2 is not None and (f1[:2], f2[:2]) == want
    ints = 0
    for _ in range(samples):
        w = rng.randrange(0, 10 ** 30)
        D = D0 + D1 * w
        x = x0 + x1 * w
        y = y0 + y1 * w
        if D > 0 and (Tk(D, K), Tk(9 * D - 1, K)) == ((x, y) if kind == "S" else (y, x)):
            ints += 1
    return ident, ints


def replay(src, rows, perturb=True, seed=214, samples=20):
    """exact replay of every listed caller; perturbations (+2^20, +2^K, slope x3) must break every contact."""
    rng = random.Random(seed)
    bad, report = 0, []
    for r in rows:
        K = r["clock"]
        D0, D1 = build_D(src, r["kind"], r["word"])
        ident, ints = check_caller(src, r["kind"], K, D0, D1, rng, samples)
        ok = ident and ints == samples and (D0, D1) == (r["D0"], r["D1"])
        pert = []
        if perturb:
            for d0, d1 in ((D0 + 2 ** 20, D1), (D0 + 2 ** K, D1), (D0, 3 * D1)):
                i2, n2 = check_caller(src, r["kind"], K, d0, d1, rng, samples)
                pert.append(not i2 and n2 == 0)
            ok = ok and all(pert)
        bad += not ok
        report.append(dict(kind=r["kind"], clock=K, ok=ok, identity=ident, integers=ints, perturb_broken=pert))
    return dict(callers=len(rows), failures=bad, samples=samples, report=report)


def parse_residue(txt, factor=None):
    """'r/m' with m = 2^a 3^b -> (a, r mod 2^a, b, r mod 3^b); empty -> no filter"""
    if not txt:
        return (0, 0, 0, 0)
    r, _, m = txt.partition("/")
    m, a, b = int(m), 0, 0
    while m % 2 == 0:
        m //= 2
        a += 1
    while m % 3 == 0:
        m //= 3
        b += 1
    if m != 1:
        raise ValueError("residue modulus must be 2^a 3^b")
    r = int(r)
    return (a, r % 2 ** a, b, r % 3 ** b)


def parse_bound(c, e):
    """D < c * 2^e * S  ->  log2 bound"""
    return log2(c) + e
