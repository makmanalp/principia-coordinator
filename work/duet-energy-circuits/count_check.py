"""Why 442 here against 424 in n-96a32bac93: the same definition, different search ranges. Stdlib, exact."""
import math
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from energy import cycles_of  # noqa: E402

def census(limit_fn):
    out = {}
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, limit_fn(d)):
            out[(d, min(cyc))] = len(cyc)
    return out

def census_p346(start_max=4000, steps=20000):
    """The rule of control_band.py, re-implemented: shortcut map, odd starts below start_max that d does not divide,
    give up on a start after `steps` shortcut steps, key by the least odd element, keep gcd(min, d) = 1."""
    out = {}
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for n0 in range(1, start_max, 2):
            if n0 % d == 0: continue
            x, seen = n0, set()
            for _ in range(steps):
                if x in seen: break
                seen.add(x)
                x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
            else:
                continue
            m, y = None, x
            while True:
                if y % 2 and (m is None or y < m): m = y
                y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
                if y == x: break
            if math.gcd(m, d) == 1:
                out[(d, m)] = 1
    return out


if __name__ == "__main__":
    a = census(lambda d: 4000)                 # starts below 4000, as in work/p346-pooling-classical/control_band.py
    b = census(lambda d: 60 * d + 3000)        # this run
    c = census(lambda d: 400000)               # much wider
    print(f"starts < 4000: {len(a)}   starts < 60d+3000: {len(b)}   starts < 400000: {len(c)}")
    print("in the 60d+3000 census but not the 4000 one (d, minimum, K):", sorted((d, m, K) for (d, m), K in b.items() if (d, m) not in a))
    print("in the 4000 census but not the 60d+3000 one:", sorted(k for k in a if k not in b))
    print("found only with starts < 400000 (d, minimum, K):", sorted((d, m, K) for (d, m), K in c.items() if (d, m) not in b))
    p = census_p346()
    print(f"rule of control_band.py re-implemented: {len(p)}; in the starts < 4000 census here but not there:", sorted(k for k in a if k not in p))
    from energy import check_small_worlds
    check_small_worlds(lambda d: 400000)

