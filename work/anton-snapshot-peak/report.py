"""Tables for README.md from data/<world>.jsonl (Pandoro255, 21 Dec 2026).

python3 report.py peaks          sqrt(k) * max_{y in B(k,M)} P_k(y), three variants
python3 report.py mins           top y per main band: share of mass that dipped below y first
python3 report.py orbit          sqrt(k) * P_k(T^r a) along anchor orbits, weakest triple
python3 report.py compare PATH   anton's evidence/snapshot.json tables, field by field
python3 report.py fit            least-squares slope of log(peak) on log k, band M = 4
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/anton-late-exit")
from le import WORLDS, step  # noqa: E402  # ty: ignore

DATA = Path(__file__).parent / "data"
ORDER = ("3x+1", "3x-1", "3x+5", "5x+1")
BANDS = (1, 2, 4, 8, 16, 32, 64, 128, 256)

Row = dict[str, object]


def load(world: str) -> list[Row]:
    p = DATA / f"{world}.jsonl"
    return [json.loads(line) for line in p.read_text().splitlines() if line.strip()]


def returns(y: int, s: int, q: int, d: int) -> bool:
    v = y
    for _ in range(s):
        v = step(v, q, d)
        if v == y:
            return True
    return False


def periodic(y: int, q: int, d: int, horizon: int = 400) -> bool:
    return returns(y, horizon, q, d)


def counts(r: Row) -> dict[int, int]:
    c = r["cnt"]
    assert isinstance(c, dict)
    return {int(y): int(v) for y, v in c.items()}


def band(r: Row, M: int, world: str, variant: str) -> tuple[int, int, int, int, int]:
    """(peak count, argmax y (smallest on ties), total, distinct, number of ties)."""
    q, d = WORLDS[world]
    s = int(str(r["s"]))
    c = counts(r)
    best, arg, tot, dist, ties = 0, 0, 0, 0, 0
    for y in range(M + 1, 4 * M + 1):
        if returns(y, s, q, d):
            continue
        if variant in ("B", "C") and periodic(y, q, d):
            continue
        if variant == "C" and y in (1, 2, 4):
            continue
        v = c.get(y, 0)
        tot += v
        dist += v > 0
        if v > best:
            best, arg, ties = v, y, 1
        elif v == best and v > 0:
            ties += 1
    return best, arg, tot, dist, ties


def scaled(r: Row, count: int) -> float:
    return math.sqrt(int(str(r["k"]))) * count / int(str(r["XN"]))


def peaks() -> None:
    for world in ORDER:
        variants = ("A", "B", "C") if world == "3x+1" else ("A", "B")
        for var in variants:
            print(
                f"\n{world} variant {var}: sqrt(k)*peak (argmax y); * = band beyond M <= s"
            )
            print("| k | J | s | " + " | ".join(f"M={M}" for M in BANDS) + " |")
            print("|---" * (3 + len(BANDS)) + "|")
            for r in load(world):
                s = int(str(r["s"]))
                cells = []
                for M in BANDS:
                    p, y, *_ = band(r, M, world, var)
                    star = "" if M <= s else "*"
                    cells.append(f"{scaled(r, p):.4f} ({y}){star}")
                print(f"| {r['k']} | {r['J']} | {s} | " + " | ".join(cells) + " |")


def mins() -> None:
    print(
        "| world | k | M | top y | sqrt(k)P | share mn<y | share mn<=M | modal mn (share) |"
    )
    print("|---|---|---|---|---|---|---|---|")
    for world in ORDER:
        for r in load(world):
            k = int(str(r["k"]))
            if k not in (14, 18, 22, 26):
                continue
            s = int(str(r["s"]))
            mn_all = r["mins"]
            assert isinstance(mn_all, dict)
            for M in BANDS:
                if M > s:
                    continue
                p, y, *_ = band(r, M, world, "A")
                if p == 0:
                    print(f"| {world} | {k} | {M} | - | 0 | - | - | - |")
                    continue
                cm = {int(a): int(b) for a, b in mn_all[str(y)].items()}
                tot = sum(cm.values())
                assert tot == p
                below = sum(v for m, v in cm.items() if m < y) / tot
                lowM = sum(v for m, v in cm.items() if m <= M) / tot
                mm = max(cm, key=lambda m: cm[m])
                print(
                    f"| {world} | {k} | {M} | {y} | {scaled(r, p):.4f} | {below:.3f} | "
                    f"{lowM:.3f} | {mm} ({cm[mm] / tot:.3f}) |"
                )


def orbit() -> None:
    for world in ORDER:
        rows = load(world)
        for a in ("7", "27"):
            orb = rows[0]["orbits"]
            assert isinstance(orb, dict)
            vs = [int(v) for v in orb[a]]
            print(f"\n{world} anchor {a}: orbit {vs[:13]}")
            print("| k | s | sqrt(k)P_k(T^r a), r = 0..12 | weakest triple max (r) |")
            print("|---|---|---|---|")
            for r in rows:
                if int(str(r["k"])) % 2:
                    continue
                c = counts(r)
                ex = r["extra"]
                assert isinstance(ex, dict)
                c.update({int(y): int(v) for y, v in ex.items()})
                vals = [scaled(r, c.get(v, 0)) for v in vs[:13]]
                trip = [(max(vals[i : i + 3]), i) for i in range(11)]
                w, i = min(trip)
                cells = " ".join(f"{v:.3f}" for v in vals)
                print(f"| {r['k']} | {r['s']} | {cells} | {w:.4f} ({i}) |")


def compare(path: str) -> None:
    ref = json.loads(Path(path).read_text())
    names = {1: "3x+1", -1: "3x-1", 5: "3x+5"}
    ok = bad = 0
    for t in ref["tables"]:
        if t["planted"]:
            continue
        world = names[t["odd_add"]]
        r = next(x for x in load(world) if x["k"] == t["k"])
        assert r["J"] == t["J"] and r["XN"] == t["cells"], (world, t["k"])
        for b in t["bands"]:
            p, y, tot, dist, ties = band(r, b["M"], world, "A")
            mine = (tot, p, y, dist)
            theirs = (b["total"], b["peak"], b["target"], b["distinct"])
            same = mine == theirs
            ok += same
            bad += not same
            if not same:
                print(
                    "DIFF",
                    world,
                    t["k"],
                    b["M"],
                    "mine",
                    mine,
                    "theirs",
                    theirs,
                    "ties",
                    ties,
                )
    print(
        f"bands compared: {ok + bad}; identical in (total, peak, target, distinct): {ok}"
    )


def fit() -> None:
    for world in ORDER:
        for var in ("A", "B"):
            xs, ys = [], []
            for r in load(world):
                k = int(str(r["k"]))
                if k < 16:
                    continue
                p, *_ = band(r, 4, world, var)
                if p:
                    xs.append(math.log(k))
                    ys.append(math.log(p / int(str(r["XN"]))))
            if len(xs) < 3:
                print(world, var, "too few nonzero points")
                continue
            mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
            sl = sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum(
                (a - mx) ** 2 for a in xs
            )
            print(f"{world} {var}: peak ~ k^({sl:.2f}) over k = 16..26 (n = {len(xs)})")


def main(argv: list[str]) -> None:
    cmds = {"peaks": peaks, "mins": mins, "orbit": orbit, "fit": fit}
    if argv[:1] == ["compare"]:
        compare(argv[1])
    elif argv[:1] and argv[0] in cmds:
        cmds[argv[0]]()
    else:
        print(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
