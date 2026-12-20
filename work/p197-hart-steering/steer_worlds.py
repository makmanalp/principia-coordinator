"""World transcription of the steering half of Hart's affine criterion (stdlib, exact integers).

World (m, d): T(x) = x/2 (x even), (m x + d)/2 (x odd).  3x+1 = (3, 1), 3x-1 = (3, -1), 3x+5 = (3, 5),
5x+1 = (5, 1).  Written from the Lean statements of AffineCriterionSteerCore (ArmState, stepOrd,
relMergeStep, rhoConst) and AffineCriterionBase (SteeringGuarantee, AffineForm.stepEven/norm).

Subcommands
  table   : check the relative-step table (grade h, offset b) against a literal transcription of
            `stepOrd` on random arm states (W = 1), every bit choice.
  literal : iterate the literal transcription of `relMergeStep` (3 -> m, 1 -> d) from every state in
            a box; report states that fail to reach (0, 0) and the cycle found.
  game    : backward fixpoint: which box states can reach (0, 0) under SOME bit sequence (moves
            leaving the search region are dropped, so 'reachable' is exact, 'unreachable' is relative
            to the region).
  conj    : 3x-1 only: the conjugated prescription (h, b) -> neg(relMergeStep(h, -b)) terminates.
  drift   : average over the two bits of sqrt(U') / sqrt(U) for large-U states, vs the constant
            (sqrt(1/2) + sqrt(m/2)) / 2 (rhoConst for m = 3).
  witness : 3x+5: column pairs (2^k n + r, 2^k n + r') with r = r' mod 5 and distinct 3x+5
            normalizations; adjacent changes vs P/Q discrepancies of g = 1_{5 | x}.
"""

from __future__ import annotations

import math
import random
import sys

WORLDS: dict[str, tuple[int, int]] = {"3x+1": (3, 1), "3x-1": (3, -1), "3x+5": (3, 5), "5x+1": (5, 1)}

State = tuple[int, int]  # (grade h, offset b); (0, b) and (0, -b) are identified by arm swap


def tstep(m: int, d: int, x: int) -> int:
    return x // 2 if x % 2 == 0 else (m * x + d) // 2


def canon(s: State) -> State:
    h, b = s
    return (0, abs(b)) if h == 0 else s


# ---------- literal transcription of the Lean ArmState step ----------
Arm = tuple[int, int, int, int]  # (e0, e1, c0, c1): z_i(y) = m^{e_i} y + c_i  (W = 1)


def step_ord(m: int, d: int, st: Arm, bit: int) -> Arm:
    e0, e1, c0, c1 = st
    v0 = m**e0 * bit + c0
    v1 = m**e1 * bit + c1
    p0, p1 = v0 % 2, v1 % 2
    return (e0 + p0, e1 + p1, tstep(m, d, v0), tstep(m, d, v1))


def grade_offset(m: int, st: Arm) -> State:
    e0, e1, c0, c1 = st
    if e0 <= e1:
        return (e1 - e0, c1 - m ** (e1 - e0) * c0)
    return (e0 - e1, c0 - m ** (e0 - e1) * c1)


def moves(m: int, d: int, s: State) -> list[State]:
    """All successor (grade, offset) states, one per choice of the low arm's parity."""
    h, b = s
    if h == 0 and b == 0:
        return [(0, 0)]
    out: list[State] = []
    if h == 0:
        for bb in (b, -b):  # either arm may be called 'low'
            if bb % 2 == 0:
                out += [(0, bb // 2), (0, m * bb // 2)]
            else:
                out += [(1, (m * bb + d) // 2), (1, (d - m * bb) // 2)]
        return sorted({canon(x) for x in out})
    if b % 2 == 0:
        out += [(h, b // 2), (h, (m * b + d * (1 - m**h)) // 2)]
    else:
        out += [(h + 1, (m * b + d) // 2), (h - 1, (b - m ** (h - 1) * d) // 2)]
    return sorted({canon(x) for x in out})


def cmd_table(world: str, trials: int) -> None:
    m, d = WORLDS[world]
    rng = random.Random(197)
    bad = 0
    for _ in range(trials):
        e0, e1 = rng.randrange(0, 6), rng.randrange(0, 6)
        st = (e0, e1, rng.randrange(-500, 500), rng.randrange(-500, 500))
        s = grade_offset(m, st)
        allowed = set(moves(m, d, s))
        for bit in (0, 1):
            s2 = canon(grade_offset(m, step_ord(m, d, st, bit)))
            if s2 not in allowed:
                bad += 1
                if bad <= 3:
                    print(f"  MISMATCH {world} st={st} s={s} bit={bit} -> {s2} not in {sorted(allowed)}")
    print(f"table {world}: {trials} random arm states x 2 bits, mismatches = {bad}")


def lit_step(m: int, d: int, s: State) -> State:
    """Literal transcription of Lean `relMergeStep` with 3 -> m and 1 -> d."""
    h, b = s
    if h == 0:
        if b == 0:
            return (0, 0)
        a = abs(b)
        return (0, a // 2) if a % 2 == 0 else (1, (m * a + d) // 2)
    if b == 0:
        return (h, (d - d * m**h) // 2)
    if b % 2 == 0:
        return (h, b // 2)
    return (h - 1, (b - m ** (h - 1) * d) // 2)


def conj_step(s: State) -> State:
    """3x-1 prescription conjugated by x -> -x from the 3x+1 relMergeStep."""
    h, b = s
    h2, b2 = lit_step(3, 1, (h, -b))
    return (h2, -b2)


def run_until(stepf, s: State, cap: int) -> tuple[bool, int, list[State]]:
    seen: dict[State, int] = {}
    path: list[State] = []
    cur = s
    for i in range(cap):
        if cur == (0, 0):
            return True, i, []
        key = canon(cur)
        if key in seen:
            return False, i, path[seen[key]:]
        seen[key] = len(path)
        path.append(key)
        cur = stepf(cur)
    return False, cap, []


def cmd_literal(world: str, hmax: int, bmax: int, conj: bool = False) -> None:
    m, d = WORLDS[world]
    stepf = conj_step if conj else (lambda s: lit_step(m, d, s))
    fails: list[tuple[State, list[State]]] = []
    worst = 0
    total = 0
    for h in range(hmax + 1):
        for b in range(-bmax, bmax + 1):
            total += 1
            ok, n, cyc = run_until(stepf, (h, b), 100000)
            if ok:
                worst = max(worst, n)
            else:
                fails.append(((h, b), cyc))
    tag = "conjugated" if conj else "literal"
    print(f"{tag} relMergeStep {world}: box h<={hmax}, |b|<={bmax}: {total} states, "
          f"non-terminating = {len(fails)}, max merge time among terminating = {worst}")
    for s, cyc in fails[:3]:
        print(f"   from {s}: cycle {cyc[:8]}{' ...' if len(cyc) > 8 else ''}")


def cmd_game(world: str, hbox: int, bbox: int, hreg: int, breg: int) -> None:
    m, d = WORLDS[world]
    region = [canon((h, b)) for h in range(hreg + 1) for b in range(-breg, breg + 1)]
    region_set = set(region)
    succ = {s: [t for t in moves(m, d, s) if t in region_set] for s in region_set}
    reach = {(0, 0)}
    changed = True
    while changed:
        changed = False
        for s in region_set:
            if s not in reach and any(t in reach for t in succ[s]):
                reach.add(s)
                changed = True
    box = {canon((h, b)) for h in range(hbox + 1) for b in range(-bbox, bbox + 1)}
    unreached = sorted(box - reach)
    print(f"game {world}: region h<={hreg}, |b|<={breg}; box h<={hbox}, |b|<={bbox}: "
          f"{len(box)} states, can reach (0,0): {len(box) - len(unreached)}, not reached: {len(unreached)}"
          f"{'  e.g. ' + str(unreached[:6]) if unreached else ''}")
    if d % 5 == 0:
        nz = [s for s in unreached if s[1] % 5 != 0]
        print(f"   of the unreached, offset not = 0 mod 5: {len(nz)} (mod-5 invariant predicts all with 5 not| b)")
        z = [s for s in box if s[1] % 5 != 0 and s in reach]
        print(f"   box states with 5 not| b that DO reach (0,0): {len(z)}")


def cmd_drift(world: str) -> None:
    m, d = WORLDS[world]
    const = (math.sqrt(0.5) + math.sqrt(m / 2)) / 2
    rng = random.Random(7)
    ratios: list[float] = []
    for _ in range(4000):
        e0 = rng.randrange(0, 4)
        e1 = e0 + rng.randrange(0, 4)
        c0 = rng.randrange(-10, 10)
        c1 = rng.randrange(10**12, 10**13) * rng.choice((-1, 1))
        st = (e0, e1, c0, c1)
        h, b = grade_offset(m, st)
        u = abs(b) / m**h
        s = 0.0
        for bit in (0, 1):
            h2, b2 = grade_offset(m, step_ord(m, d, st, bit))
            s += math.sqrt(abs(b2) / m**h2)
        ratios.append(s / 2 / math.sqrt(u))
    print(f"drift {world}: (sqrt(1/2)+sqrt({m}/2))/2 = {const:.6f}; large-U states: avg-over-bits "
          f"sqrt(U')/sqrt(U) min {min(ratios):.6f} max {max(ratios):.6f}  -> contraction {'YES' if max(ratios) < 1 else 'NO'}")


def norm_world(m: int, d: int, a: int, b: int) -> tuple[int, int]:
    """AffineForm.norm transcribed: apply stepEven while the slope is even."""
    while a % 2 == 0:
        if b % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = m * (a // 2), (m * b + d) // 2
    return a, b


def cmd_witness(kmax: int, X: int) -> None:
    m, d = 3, 5
    g = lambda x: x % 5 == 0  # noqa: E731
    assert all(g(tstep(m, d, x)) == g(x) for x in range(0, 10**5)), "1_{5|x} not T5-invariant"
    adj = sum(1 for x in range(X, 2 * X) if g(x) != g(x + 1))
    print(f"witness 3x+5: g = 1_(5|x) is T5-invariant on [0,1e5) (FinDefect g 0); adjChanges on [X,2X), X={X}: {adj} = {adj / X:.4f} X")
    for k in range(3, kmax + 1):
        pairs = [(r, r2) for r in range(2**k) for r2 in range(r + 1, 2**k) if (r2 - r) % 5 == 0]
        good = [(r, r2) for r, r2 in pairs if norm_world(m, d, 2**k, r) != norm_world(m, d, 2**k, r2)]
        lo, hi = X // 4, 4 * X
        maxdisc = max(sum(1 for n in range(lo, hi + 1) if g(2**k * n + r) != g(2**k * n + r2)) for r, r2 in good)
        ex = good[0]
        print(f"  k={k}: pairs r<r' with r=r' mod 5: {len(pairs)}, with distinct 3x+5 norms: {len(good)}; "
              f"max P/Q discrepancy on [X/4,4X]: {maxdisc}; e.g. {ex}: norms {norm_world(m, d, 2**k, ex[0])} vs {norm_world(m, d, 2**k, ex[1])}")


def main() -> None:
    cmd = sys.argv[1]
    if cmd == "table":
        for w in WORLDS:
            cmd_table(w, 20000)
    elif cmd == "literal":
        for w in WORLDS:
            cmd_literal(w, 8, 400)
        cmd_literal("3x-1", 8, 400, conj=True)
    elif cmd == "game":
        for w in WORLDS:
            cmd_game(w, 6, 60, 12, 6000)
    elif cmd == "drift":
        for w in WORLDS:
            cmd_drift(w)
    elif cmd == "witness":
        cmd_witness(8, 2**14)
    else:
        raise SystemExit(f"unknown subcommand {cmd}")


if __name__ == "__main__":
    main()
