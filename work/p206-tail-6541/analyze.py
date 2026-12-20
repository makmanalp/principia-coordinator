"""Summaries for backlog #423 (Pandoro206): class share, terminal share by octave, fibres, tail quantity.

Input lines (tail.c / ref.py format): x status first_drop sigma cycle_min lam steps.
A start x is a terminal iff first_drop == -1 (no later orbit point below x), i.e. Sigma(x) == x.
"""

from __future__ import annotations

import gzip
import json
import math
import sys
from collections import Counter, defaultdict

M_BAL = 364625035073295549935  # balanced (65,41) cycle minimum


def rows(path: str) -> list[list[str]]:
    with open(path) as fh:
        return [ln.split() for ln in fh if ln.strip()]


def octave(x: int) -> int:
    return x.bit_length()  # x in [2^(k-1), 2^k)


def wilson_upper0(n: int) -> float:
    """One-sided 95% upper bound for a share when 0 of n hit (rule of three, exact form)."""
    return 1 - 0.05 ** (1 / n) if n else 1.0


def summarize_full(path: str, label: str) -> dict[str, object]:
    rs = [r for r in rows(path)]
    bad = [r for r in rs if r[1] != "ok"]
    ok = [r for r in rs if r[1] == "ok"]
    by_oct: dict[int, list[int]] = defaultdict(lambda: [0, 0, 0])  # n, terminals, balanced
    cmins: Counter[int] = Counter()
    lam_c: Counter[int] = Counter()
    for r in ok:
        x, fd, cm, lam = int(r[0]), int(r[2]), int(r[4]), int(r[5])
        o = by_oct[octave(x)]
        o[0] += 1
        o[1] += fd == -1
        o[2] += cm == M_BAL
        cmins[cm] += 1
        lam_c[lam] += 1
    n = len(ok)
    bal = sum(v[2] for v in by_oct.values())
    top = max(cmins)
    return {
        "label": label,
        "starts": len(rs),
        "not_ok": len(bad),
        "balanced": bal,
        "balanced_share_upper95": wilson_upper0(n) if bal == 0 else None,
        "terminal_share": sum(v[1] for v in by_oct.values()) / n,
        "by_octave": {k: {"n": v[0], "terminal": v[1], "nonterminal": v[0] - v[1], "balanced": v[2]}
                      for k, v in sorted(by_oct.items())},
        "distinct_cycles": len(cmins),
        "largest_cycle_min": str(top),
        "largest_cycle_min_log2": math.log2(top),
        "cycle_lengths": dict(sorted(lam_c.items())),
    }


def fibres_and_tail(path: str, V_list: list[int]) -> dict[str, object]:
    ok = [r for r in rows(path) if r[1] == "ok"]
    X = max(int(r[0]) for r in ok)
    F: Counter[int] = Counter(int(r[3]) for r in ok)
    nonterm = [(int(r[0]), int(r[3]), int(r[2])) for r in ok if int(r[2]) != -1]
    sizes = Counter(F.values())
    tail = {}
    for V in V_list:
        tail[f"2^{V.bit_length() - 1}"] = sum(1 for r in ok if int(r[3]) > V) / len(ok)
    return {
        "X": X,
        "starts": len(ok),
        "terminals": len(F),
        "fibre_size_histogram": dict(sorted(sizes.items())),
        "max_fibre": max(F.values()),
        "nonterminal_starts": [{"x": x, "sigma": s, "first_drop_step": fd} for x, s, fd in nonterm[:40]],
        "nonterminal_count": len(nonterm),
        "tail_share_sigma_gt_V": tail,
    }


def compare_p198(path: str, p198: str) -> dict[str, int]:
    mine = {int(r[0]): int(r[4]) for r in rows(path) if r[1] == "ok"}
    match = diff = 0
    with gzip.open(p198, "rt") as fh:
        for ln in fh:
            f = ln.split()
            x = int(f[0])
            if x in mine:
                if f[1] == "ok" and int(f[2]) == mine[x]:
                    match += 1
                else:
                    diff += 1
    return {"compared": match + diff, "match": match, "diff": diff}


def term_curve(path: str) -> dict[int, dict[str, int]]:
    out: dict[int, list[int]] = defaultdict(lambda: [0, 0, 0])
    for r in rows(path):
        x = int(r[0])
        o = out[octave(x)]
        o[0] += 1
        o[1] += r[1] == "ok" and r[2] == "-1"
        o[2] += r[1] not in ("ok", "drop")
    return {k: {"n": v[0], "terminal": v[1], "other": v[2]} for k, v in sorted(out.items())}


def hi_table(path: str) -> dict[int, dict[str, object]]:
    """Full-mode samples by octave: terminal share, tail shares #{Sigma > V}, where Sigma sits."""
    by: dict[int, list[list[str]]] = defaultdict(list)
    for r in rows(path):
        by[octave(int(r[0]))].append(r)
    out: dict[int, dict[str, object]] = {}
    for k, rs in sorted(by.items()):
        ok = [r for r in rs if r[1] == "ok"]
        sig = sorted(int(r[3]) for r in ok)
        out[k] = {
            "n": len(rs),
            "not_ok": len(rs) - len(ok),
            "terminal": sum(r[2] == "-1" for r in ok),
            "balanced": sum(int(r[4]) == M_BAL for r in ok),
            "sigma_is_cycle_min": sum(r[3] == r[4] for r in ok),
            "tail_share": {f"2^{v}": sum(s > (1 << v) for s in sig) / len(ok) for v in (10, 20, 30, 40, 50, 60)},
            "log2_sigma_q": [round(math.log2(sig[int(q * (len(sig) - 1))]), 2) for q in (0, 0.01, 0.1, 0.5, 0.9, 1)],
        }
    return out


def main(argv: list[str]) -> int:
    rng, smp, term, p198, out = argv[1:6]
    if len(argv) > 6:
        hi = hi_table(argv[6])
        for k, v in hi.items():
            print(k, json.dumps(v))
        with open(out.replace(".json", "_hi.json"), "w") as fh:
            json.dump(hi, fh, indent=1)
    res = {
        "range": summarize_full(rng, "exhaustive odd admissible [1, 2^18]"),
        "range_fibres": fibres_and_tail(rng, [1 << 10, 1 << 14]),
        "range_vs_p198": compare_p198(rng, p198),
        "sample": summarize_full(smp, "uniform samples, octaves 19..24"),
        "term_curve": term_curve(term),
    }
    with open(out, "w") as fh:
        json.dump(res, fh, indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != "range_fibres"}, indent=None)[:6000])
    print(json.dumps(res["range_fibres"], indent=None)[:3000])
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
