"""Own cycle finder for 3x+d (d odd, prime to 3). Stdlib only. Pandoro357."""
from math import gcd


def odd_succ(x: int, d: int) -> tuple[int, int]:
    y, e = 3 * x + d, 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def find_cycles(d: int, start_max: int = 4001, steps: int = 400, primitive: bool = True) -> list[list[int]]:
    """Primitive odd cycles of 3x+d with an element |x| <= start_max, sign of x same as... (x>0 only)."""
    seen: dict[int, list[int]] = {}
    for s in range(1, start_max + 1, 2):
        if s % 3 == 0 and d % 3 != 0:
            pass
        x, path = s, []
        for _ in range(steps):
            path.append(x)
            x, _e = odd_succ(x, d)
            if x <= 0 or x > 10**15:
                break
            if x in path:
                cyc = path[path.index(x):]
                g = 0
                for c in cyc:
                    g = gcd(g, c)
                if g == 1 or not primitive:  # primitive unless scaled copies wanted
                    seen.setdefault(min(cyc), cyc)
                break
    out = []
    for mn, cyc in sorted(seen.items()):
        i = cyc.index(mn)
        out.append(cyc[i:] + cyc[:i])
    return out


def ks(cyc: list[int], d: int) -> tuple[int, int]:
    return len(cyc), sum(odd_succ(x, d)[1] for x in cyc)
