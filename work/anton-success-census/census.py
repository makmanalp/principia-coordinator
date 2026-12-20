"""Success-word census on actual orbits (Pandoro242, for anton's n-cb059712d1).

World: T(n) = n/2 (n even), (m n + d)/2 (n odd). Pairing as in the note: x with shortcut opening 11
(x odd, Tx odd), companion y odd, X_t = T^(t+2) x (input), Y_t = T^(t+1) y (output); chart Y = A X + B.
Companion per world: y = (x - d)/2 for 3x+d (so Ty = (Tx - d)/2; for d = 1 this is anton's (x-1)/2),
y = (x + 1)/2 for 5x+1.

Per start we measure, with exact integers:
  strict success at cut s: some legal input word w (in {1,011}*, |w| <= 17) equals X's own next bits and
      the companion's output v (Y's own next |w| bits; consistent with the chart rule) has
      64 (m^j - 2^n) > p, p = sum_{v_i=1} 2^i m^{#ones after i} d  (anton's R_v(64) < 64; d = 1 is his case)
  wait(s): least k >= 0 with a strict success starting at s + k
  tile: largest T such that [0, T) is cut into consecutive strict successes from cut 0
  Zgood(T): 2^T (Y_T + C) <= m^{J_T} (Y_0 + C), C = 65  (the group condition R_V(65) <= 65 composed
      from cut 0 to T; see README for the two-line proof that groups exist iff Zgood holds infinitely often)
  gX: glide of x in the X clock (least t with X_t < x);  L: last T <= horizon with Zgood(T).
Run: python3 -I census.py <world: 3x+1|3x-1|3x+5|5x+1> <xmin> <xmax> [horizon=600] [out.tsv]
"""

from __future__ import annotations

import sys
from collections import Counter

CAP = 64
C = 65
MAXW = 17


def legal_set(maxlen: int) -> list[set[str]]:
    by: list[set[str]] = [{""}]
    for k in range(1, maxlen + 1):
        s = {w + "1" for w in by[k - 1]}
        if k >= 3:
            s |= {w + "011" for w in by[k - 3]}
        by.append(s)
    return by


LEGAL = legal_set(MAXW)


def world(name: str) -> tuple[int, int]:
    return {"3x+1": (3, 1), "3x-1": (3, -1), "3x+5": (3, 5), "5x+1": (5, 1)}[name]


def step(n: int, m: int, d: int) -> int:
    return (m * n + d) // 2 if n & 1 else n // 2


def companion(x: int, m: int, d: int) -> int | None:
    """Return odd y with the 11-opening pairing, or None if x is not eligible."""
    if not (x & 1) or not (step(x, m, d) & 1):
        return None
    y = (x - d) // 2 if m == 3 else (x + 1) // 2
    if y <= 0 or not (y & 1) or y >= x:
        return None
    return y


def is_success(v: list[int], m: int, d: int) -> bool:
    n = len(v)
    j = 0
    p = 0
    for i in range(n - 1, -1, -1):
        if v[i]:
            p += (1 << i) * m**j * d
            j += 1
    return CAP * (m**j - (1 << n)) > p


def analyse(x: int, m: int, d: int, horizon: int) -> dict[str, object] | None:
    y = companion(x, m, d)
    if y is None:
        return None
    X = step(step(x, m, d), m, d)
    Y = step(y, m, d)
    xs, ys = [X], [Y]
    for _ in range(horizon + MAXW):
        xs.append(step(xs[-1], m, d))
        ys.append(step(ys[-1], m, d))
    bx = [v & 1 for v in xs]
    by = [v & 1 for v in ys]
    # strict success starts and their lengths
    succ: list[list[int]] = []
    for s in range(horizon):
        lens = []
        w = ""
        for n in range(1, MAXW + 1):
            w += str(bx[s + n - 1])
            if w in LEGAL[n] and is_success(by[s : s + n], m, d):
                lens.append(n)
        succ.append(lens)
    # glide of x in the X clock
    gX = next((t for t, v in enumerate(xs) if v < x), -1)
    # waiting times
    nxt = [10**9] * (horizon + 1)
    for s in range(horizon - 1, -1, -1):
        nxt[s] = s if succ[s] else nxt[s + 1]
    # tiling from cut 0
    reach = [False] * (horizon + MAXW + 1)
    reach[0] = True
    tile = 0
    for s in range(horizon):
        if reach[s]:
            tile = s
            for n in succ[s]:
                reach[s + n] = True
    for s in range(horizon, horizon + MAXW + 1):
        if reach[s]:
            tile = s
    # Z condition
    J = 0
    lastgood = 0
    ngood = 0
    for T in range(1, horizon + 1):
        J += by[T - 1]
        if (1 << T) * (ys[T] + C) <= m**J * (Y + C):
            lastgood = T
            ngood += 1
    gY = next((t for t, v in enumerate(ys) if v < Y), -1)
    return {
        "x": x,
        "y": y,
        "gX": gX,
        "gY": gY,
        "succ_frac": sum(1 for s in succ if s) / horizon,
        "nxt": nxt,
        "tile": tile,
        "lastgood": lastgood,
        "ngood": ngood,
    }


def main() -> None:
    name = sys.argv[1]
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    horizon = int(sys.argv[4]) if len(sys.argv) > 4 else 600
    out = sys.argv[5] if len(sys.argv) > 5 else None
    m, d = world(name)
    waits: Counter[int] = Counter()
    worst = (0, 0, 0)
    rows = []
    for x in range(lo, hi):
        r = analyse(x, m, d, horizon)
        if r is None:
            continue
        nxt = r["nxt"]
        assert isinstance(nxt, list)
        gX = r["gX"]
        assert isinstance(gX, int)
        win = gX if 0 < gX <= horizon - MAXW else horizon - MAXW  # cuts inside x's glide (or horizon)
        for s in range(win):
            w = nxt[s] - s
            waits[min(w, 10**6)] += 1
            if w > worst[0] and w < 10**8:
                worst = (w, int(r["x"]), s)  # type: ignore[arg-type]
        rows.append(r)
    n = len(rows)
    tot = sum(waits.values())
    print(f"world {name}  starts {n}  x in [{lo},{hi})  horizon {horizon}")
    print("  wait-to-next-strict-success over cuts inside x's glide: total cuts", tot)
    cum = 0
    for k in sorted(waits):
        cum += waits[k]
        if k <= 12 or waits[k] and k % 5 == 0:
            print(f"    wait {k:>4}: {waits[k]:>10}  cum {cum / tot:.6f}")
    print("  worst wait", worst)
    sf = sum(float(r["succ_frac"]) for r in rows) / max(n, 1)  # type: ignore[arg-type]
    print(f"  mean share of cuts that start a strict success: {sf:.4f}")
    gx = [r for r in rows if int(r["gX"]) > 0]  # type: ignore[arg-type]
    tile_ge = sum(1 for r in gx if int(r["tile"]) >= int(r["gX"]))  # type: ignore[arg-type]
    print(f"  tiling from cut 0 by consecutive strict successes reaches x's glide end: {tile_ge}/{len(gx)}")
    tiles = Counter(min(int(r["tile"]), 50) for r in rows)  # type: ignore[arg-type]
    print("  tile length histogram (capped 50):", sorted(tiles.items())[:20])
    lg_ge = sum(1 for r in gx if int(r["lastgood"]) >= int(r["gX"]))  # type: ignore[arg-type]
    print(f"  companion Z-condition still true at some T >= x's glide end: {lg_ge}/{len(gx)}")
    never = sum(1 for r in rows if int(r["ngood"]) == 0)  # type: ignore[arg-type]
    print(f"  companion Z-condition never true in horizon: {never}/{n}")
    atend = sum(1 for r in rows if int(r["lastgood"]) >= horizon - 1)  # type: ignore[arg-type]
    print(f"  companion Z-condition true at the horizon (still alive): {atend}/{n}")
    # decoupling: how often is the companion's last good time closer to y's glide than to x's glide
    both = [r for r in rows if int(r["gX"]) > 0 and int(r["gY"]) > 0]  # type: ignore[arg-type]
    if both:
        cy = sum(
            1
            for r in both
            if abs(int(r["lastgood"]) - int(r["gY"])) < abs(int(r["lastgood"]) - int(r["gX"]))  # type: ignore[arg-type]
        )
        le = sum(1 for r in both if int(r["lastgood"]) < int(r["gY"]))  # type: ignore[arg-type]
        print(f"  last good T nearer y's glide than x's: {cy}/{len(both)};  last good < y's glide: {le}/{len(both)}")
    if out:
        with open(out, "w") as f:
            f.write("x\ty\tgX\tgY\ttile\tlastgood\tngood\tsucc_frac\n")
            for r in rows:
                f.write(
                    f"{r['x']}\t{r['y']}\t{r['gX']}\t{r['gY']}\t{r['tile']}\t{r['lastgood']}\t{r['ngood']}\t{float(r['succ_frac']):.4f}\n"  # type: ignore[arg-type]
                )


if __name__ == "__main__":
    main()
