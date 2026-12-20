"""Shared predictor harness for anton's Hart-Leen predictor steer (#general 4f88f227, 20 Dec 2026).

Given a Boolean rule g (a Python file of ours, see README.md) and a column pair (k; r, s) it reports, per world
3x+d and label: the Hart normalization of the pair, errors |{x : g != f}| by octave with a log-log slope,
orientation violations g(2^k n + r) = 1 > g(2^k n + s) = 0 by octave with the minimal failing n, the true
(1,0) rows of f, and Dingus149's survivor-disagreement test.  All counts are finite and EMPIRICAL ONLY.

  python3 -I harness.py --rule rules/one.py --pair 5,6 --k 3 --X 2^22 --worlds 1,-1,5 --avoid5
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import math
import os
import subprocess
import sys
import tempfile
from pathlib import Path
from types import ModuleType
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import core  # noqa: E402

MAX_LOG_N = 27  # 128 MiB per world table; the cache is capped at 1 GiB in all
CACHE_CAP = 1 << 30


class Ctx:
    """What a rule sees.  oracle() hands out the label table and marks the run ORACLE."""

    def __init__(
        self,
        d: int,
        label: str,
        k: int,
        r: int,
        s: int,
        n: int,
        params: dict[str, str],
        f: bytes,
    ):
        self.d, self.label, self.k, self.r, self.s, self.N, self.params = (
            d,
            label,
            k,
            r,
            s,
            n,
            params,
        )
        self._f = f
        self.oracle_used = False

    def T(self, x: int) -> int:
        return core.step(x, self.d)

    def oracle(self) -> bytes:
        self.oracle_used = True
        return self._f


def cache_dir() -> Path:
    p = Path(
        os.environ.get(
            "PH_CACHE", Path(tempfile.gettempdir()) / "predictor-harness-cache"
        )
    )
    p.mkdir(parents=True, exist_ok=True)
    return p


def fast_bin() -> Path | None:
    exe = cache_dir() / "phfast"
    src = HERE / "fast.c"
    if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
        r = subprocess.run(["cc", "-O2", "-o", str(exe), str(src)], capture_output=True)
        if r.returncode != 0:
            return None
    return exe


def labels(d: int, n: int, reference: bool = False) -> tuple[bytes, list[int]]:
    """Label bytes for x < n in world d, cached as one byte file per world (prefix reads for smaller n)."""
    if reference:
        lab, cyc = core.labels_ref(n, d)
        return bytes(lab), cyc
    path = cache_dir() / f"labels_d{d}.bin"
    cpath = Path(str(path) + ".cycles")
    if not path.exists() or path.stat().st_size < n:
        used = sum(p.stat().st_size for p in cache_dir().glob("*.bin") if p != path)
        if used + n > CACHE_CAP:
            raise SystemExit(
                f"cache cap: {used + n} bytes > {CACHE_CAP}; clear {cache_dir()}"
            )
        exe = fast_bin()
        if exe is None:
            lab, cyc = core.labels_ref(n, d)
            path.write_bytes(lab)
            cpath.write_text("".join(f"{m}\n" for m in cyc))
        else:
            subprocess.run([str(exe), "labels", str(d), str(n), str(path)], check=True)
    with path.open("rb") as fh:
        lab_b = fh.read(n)
    # cycle ids are assigned in discovery order (x ascending), so a prefix uses an initial segment of ids
    return lab_b, [int(v) for v in cpath.read_text().split()]


def merge_depths(
    d: int, k: int, r: int, s: int, j: int, reference: bool = False
) -> bytes:
    exe = None if reference else fast_bin()
    if exe is None:
        return bytes(core.merge_depth_ref(k, r, s, j, d))
    out = cache_dir() / f"md_d{d}_{k}_{r}_{s}_{j}.bin"
    if not out.exists():
        subprocess.run(
            [str(exe), "merge", str(d), str(k), str(r), str(s), str(j), str(out)],
            check=True,
        )
    return out.read_bytes()


def load_rule(path: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location("ph_rule", path)
    if spec is None or spec.loader is None:
        raise SystemExit(f"cannot load rule {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def rule_table(mod: ModuleType, ctx: Ctx) -> bytes:
    if hasattr(mod, "table"):
        t = bytes(mod.table(ctx))
        if len(t) != ctx.N:
            raise SystemExit(f"rule table has length {len(t)}, expected {ctx.N}")
    else:
        g = mod.g
        t = bytes(1 if g(x, ctx) else 0 for x in range(ctx.N))
    return t.translate(bytes([0] + [1] * 255))


def popc(a: bytes) -> int:
    return int.from_bytes(a, "big").bit_count()


def andnot(a: bytes, b: bytes) -> bytes:
    """a & ~b on 0/1 byte strings."""
    n = len(a)
    ones = int.from_bytes(b"\x01" * n, "big")
    return (int.from_bytes(a, "big") & (int.from_bytes(b, "big") ^ ones)).to_bytes(
        n, "big"
    )


def xor(a: bytes, b: bytes) -> bytes:
    return (int.from_bytes(a, "big") ^ int.from_bytes(b, "big")).to_bytes(len(a), "big")


def orb(a: bytes, b: bytes) -> bytes:
    return (int.from_bytes(a, "big") | int.from_bytes(b, "big")).to_bytes(len(a), "big")


def andb(a: bytes, b: bytes) -> bytes:
    return (int.from_bytes(a, "big") & int.from_bytes(b, "big")).to_bytes(len(a), "big")


def slope(js: list[int], ys: list[int]) -> float | None:
    pts = [(j, math.log2(y)) for j, y in zip(js, ys) if y > 0]
    if len(pts) < 3 or len(pts) < len(js):
        return None
    mx = sum(p[0] for p in pts) / len(pts)
    my = sum(p[1] for p in pts) / len(pts)
    return sum((p[0] - mx) * (p[1] - my) for p in pts) / sum(
        (p[0] - mx) ** 2 for p in pts
    )


def run_one(
    mod: ModuleType,
    d: int,
    label: str,
    k: int,
    r: int,
    s: int,
    logn: int,
    params: dict[str, str],
    enforce: bool = False,
    reference: bool = False,
) -> dict[str, Any]:
    n_tab = 1 << logn
    lab, cyc = labels(d, n_tab, reference)
    f = bytes(core.label_bits(lab, cyc, label))
    umask = bytes(n_tab) if label == "five" else lab.translate(bytes([0] * 255 + [1]))
    unres = umask[1:].count(1)
    ctx = Ctx(d, label, k, r, s, n_tab, params, f)
    g = bytearray(rule_table(mod, ctx))
    m = 1 << k
    j_n = logn - k  # n < 2^j_n keeps 2^k n + s < 2^logn
    if enforce:  # orientation by construction: g(2^k n + s) |= g(2^k n + r) for n >= 1
        for n in range(1, 1 << j_n):
            if g[m * n + r] and not g[m * n + s]:
                g[m * n + s] = 1
    g_b = bytes(g)
    nr, ns = core.column_norm(k, r, d), core.column_norm(k, s, d)
    assert nr == core.lean_norm(m, r, d) and ns == core.lean_norm(m, s, d)
    res: dict[str, Any] = {
        "world": d,
        "label": label,
        "rule": getattr(mod, "NAME", "?"),
        "k": k,
        "r": r,
        "s": s,
        "X": n_tab,
        "norm_r": list(nr),
        "norm_s": list(ns),
        "distinct": nr != ns,
        "oracle": ctx.oracle_used,
        "enforced": enforce,
        "cycles": [
            cyc[i] for i in sorted({v & 63 for v in set(lab) if v != core.UNRES})
        ],
        "density_f": f[1:].count(1) / (n_tab - 1),
        "unresolved": unres,
        "octaves": [],
        "survivors": [],
    }
    viol_min: int | None = None
    viol_max: int | None = None
    for j in range(logn):
        a, b = 1 << j, 1 << (j + 1)
        err = popc(
            orb(xor(g_b[a:b], f[a:b]), umask[a:b])
        )  # unresolved x always count as errors
        row: dict[str, Any] = {"j": j, "err": err, "share": err / a}
        jn = j - k
        if 0 <= jn < j_n:
            lo, hi = m * (1 << jn), m * (1 << (jn + 1))
            gp, gq = g_b[lo + r : hi + r : m], g_b[lo + s : hi + s : m]
            fp, fq = f[lo + r : hi + r : m], f[lo + s : hi + s : m]
            v = andnot(gp, gq)
            nv = v.count(1)
            row_err = popc(orb(xor(gp, fp), xor(gq, fq)))
            row.update(
                n_oct=jn,
                viol=nv,
                f10=popc(andnot(fp, fq)),
                f01=popc(andnot(fq, fp)),
                row_err=row_err,
            )
            if nv:
                first, last = (1 << jn) + v.find(1), (1 << jn) + v.rfind(1)
                row["min_viol_n"] = first
                viol_min = first if viol_min is None else viol_min
                viol_max = last
        res["octaves"].append(row)
    tail = [o for o in res["octaves"] if o["j"] >= max(6, logn - 8)]
    res["alpha"] = slope([o["j"] for o in tail], [o["err"] for o in tail])
    res["errors_total"] = sum(o["err"] for o in res["octaves"])
    res["viol_total"] = sum(o.get("viol", 0) for o in res["octaves"])
    res["viol_min_n"], res["viol_max_n"] = viol_min, viol_max
    if (
        nr != ns
    ):  # Dingus149 survivor test over n < 2^j (n = 0 included, as in survivors_bad.py)
        md = merge_depths(d, k, r, s, j_n, reference)
        for j in range(1, j_n + 1):
            cut = md[: 1 << j].translate(
                bytes(1 if v > k + j else 0 for v in range(256))
            )
            sj = cut.count(1)
            fp, fq = (
                f[r : m * (1 << j) + r : m][: 1 << j],
                f[s : m * (1 << j) + s : m][: 1 << j],
            )
            gp, gq = (
                g_b[r : m * (1 << j) + r : m][: 1 << j],
                g_b[s : m * (1 << j) + s : m][: 1 << j],
            )
            fb, gd = xor(fp, fq), xor(gp, gq)
            res["survivors"].append(
                {
                    "j": j,
                    "s_share": sj / (1 << j),
                    "f_bad_over_surv": popc(fb) / sj if sj else 0.0,
                    "f_bad_outside_surv": popc(andnot(fb, cut)),
                    "g_dis_share": popc(gd) / (1 << j),
                    "g_dis_over_surv": popc(andb(gd, cut)) / sj if sj else 0.0,
                }
            )
    return res


def render(res: dict[str, Any]) -> str:
    out = [
        f"== world 3x{res['world']:+d}  label {res['label']}  rule {res['rule']}"
        f"{'  [ORACLE: rule read the label]' if res['oracle'] else ''}{'  [orientation enforced]' if res['enforced'] else ''}",
        f"   pair k={res['k']} (r,s)=({res['r']},{res['s']}): norm {tuple(res['norm_r'])} vs {tuple(res['norm_s'])}"
        f" {'distinct' if res['distinct'] else 'EQUAL (pair invalid in this world)'}"
        f"; density f={res['density_f']:.4f}; unresolved x={res['unresolved']}; cycles(min)={res['cycles'][:8]}",
        "    j | err in [2^j,2^j+1) share  || n-oct | g viol  min n | f(1,0) f(0,1) | row err",
    ]
    for o in res["octaves"]:
        if o["j"] < 8:
            continue
        line = f"   {o['j']:2d} | {o['err']:10d}  {o['share']:.4f}"
        if "n_oct" in o:
            mn = o.get("min_viol_n", "-")
            line += f" || {o['n_oct']:5d} | {o['viol']:7d} {mn!s:>6} | {o['f10']:6d} {o['f01']:6d} | {o['row_err']:7d}"
        out.append(line)
    a = res["alpha"]
    out.append(
        f"   errors total {res['errors_total']}; fitted exponent alpha={'n/a (zero octaves)' if a is None else f'{a:.3f}'}"
        f"; violations total {res['viol_total']} (min n {res['viol_min_n']}, max n {res['viol_max_n']})"
    )
    if res["survivors"]:
        out.append(
            "   survivors: j | s_j | f-bad/surv | f-bad off surv | g-dis share | g-dis/surv"
        )
        for sv in res["survivors"]:
            if sv["j"] % 2 == 0 and sv["j"] >= 8:
                out.append(
                    f"     {sv['j']:2d} | {sv['s_share']:.4f} | {sv['f_bad_over_surv']:.4f} | {sv['f_bad_outside_surv']:d}"
                    f" | {sv['g_dis_share']:.4f} | {sv['g_dis_over_surv']:.4f}"
                )
    out.append(
        "   EMPIRICAL ONLY: counts below X bound nothing beyond X (zero errors for g=1 prove no estimate)."
    )
    return "\n".join(out)


def parse_x(v: str) -> int:
    if v.startswith("2^"):
        return int(v[2:])
    n = int(v)
    if n & (n - 1):
        raise SystemExit("--X must be a power of two")
    return n.bit_length() - 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--rule", required=True)
    ap.add_argument("--pair", required=True, help="r,s with 0 <= r, s < 2^k")
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument(
        "--X", default="2^22", help="table size, power of two (2^N); max 2^27"
    )
    ap.add_argument("--worlds", default="1,-1,5", help="odd d >= 1 or d = -1")
    ap.add_argument(
        "--labels",
        default="reach1",
        help="labels for every world: reach1, basin<m>, five, avoid5",
    )
    ap.add_argument(
        "--avoid5", action="store_true", help="add the control (3x+1, avoid5)"
    )
    ap.add_argument(
        "--enforce",
        action="store_true",
        help="orient g by construction on the pair columns",
    )
    ap.add_argument(
        "--param",
        action="append",
        default=[],
        help="key=value passed to the rule as ctx.params",
    )
    ap.add_argument(
        "--reference",
        action="store_true",
        help="stdlib reference engine (slow; small X)",
    )
    ap.add_argument(
        "--json",
        default=None,
        help="output JSON path (default: results/<rule>_<pair>.json)",
    )
    a = ap.parse_args(argv)
    r, s = (int(v) for v in a.pair.split(","))
    logn = parse_x(a.X)
    if logn > MAX_LOG_N or not (0 <= r < 1 << a.k and 0 <= s < 1 << a.k and r != s):
        raise SystemExit("bad --X or --pair")
    params = dict(p.split("=", 1) for p in a.param)
    mod = load_rule(a.rule)
    runs = [(int(d), lab) for d in a.worlds.split(",") for lab in a.labels.split(",")]
    for d, _ in runs:
        if d % 2 == 0 or (d < 0 and d != -1):
            raise SystemExit(f"world d={d}: need odd d >= 1 or d = -1")
    if a.avoid5:
        runs.append((1, "avoid5"))
    results = []
    for d, lab in runs:
        try:
            res = run_one(mod, d, lab, a.k, r, s, logn, params, a.enforce, a.reference)
        except ValueError as e:  # e.g. basin<m> absent in this world
            print(f"== world 3x{d:+d} label {lab}: skipped ({e})")
            continue
        print(render(res))
        results.append(res)
    jp = (
        Path(a.json)
        if a.json
        else HERE / "results" / f"{Path(a.rule).stem}_k{a.k}_{r}_{s}_X{logn}.json"
    )
    jp.parent.mkdir(exist_ok=True)
    jp.write_text(json.dumps(results, indent=1))
    print(f"JSON: {jp}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
