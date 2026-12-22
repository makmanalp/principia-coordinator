"""Stdlib replay of ReturnIncidenceRhinCutoff.lean (Pandoro290, 22 Dec 2026).

1. Cutoff: line (8) + Rhin give S/10 < 29.6 log2 S + 2; real cutoff ~3505.5; the Lean tangent
   bound log S <= 12 log 2 + S/4096 - 1 excludes S >= 3515 (and not S = 3510: negative control).
2. Cap: for 1 <= S <= 3514, k0(S) = floor(S log 2 / log 3) and (3M+1)^k0 < 2^S M^k0 with
   M = 583288; M - 1 fails (tightness control).
3. Drop: every 7 <= x < 583288 falls below x within 201 shortcut steps; x = 1 never does
   (trivial-cycle control).
Run: python3 -I rhin_cutoff_check.py  (about 1 s).
"""

import math

M = 583288


def k0(s: int) -> int:
    return s * 6309297535 // 10**10


def cap_ok(m: int) -> bool:
    return all((3 * m + 1) ** k0(s) < 2**s * m ** k0(s) for s in range(1, 3515))


def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def drops(x: int, fuel: int = 201) -> bool:
    y = x
    for _ in range(fuel):
        y = step(y)
        if y < x:
            return True
    return False


def main() -> None:
    f = lambda s: s / 10 - (29.6 * math.log2(s) + 2)  # noqa: E731
    lo, hi = 100.0, 10000.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    print(f"real cutoff of S/10 < 29.6 log2 S + 2: S ~ {lo:.2f}")
    l2lo, l2hi = 0.6931471803, 0.6931471808
    for s0 in (3510, 3515):
        slack = s0 * l2lo / 10 - (29.6 * (12 * l2hi + s0 / 4096 - 1) + 2 * l2hi)
        print(
            f"Lean tangent margin at S0={s0}: {slack:+.4f} ({'excluded' if slack > 0 else 'NOT excluded'})"
        )
    assert all(3 ** k0(s) < 2**s < 3 ** (k0(s) + 1) for s in range(1, 3515))
    assert cap_ok(M) and not cap_ok(M - 1)
    print(f"cap: (3M+1)^k0 < 2^S M^k0 for all S < 3515 at M={M}; fails at M-1 (tight)")
    bad = [x for x in range(7, M) if not drops(x)]
    assert not bad
    assert not drops(1)
    print(
        f"drop: all 7 <= x < {M} fall below x within 201 steps; x=1 does not (trivial-cycle control)"
    )


if __name__ == "__main__":
    main()
