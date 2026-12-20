"""Pandoro200: check anton's Step 1 (least representative, layer cap) for binary columns.

Written from the statement, not from anton's code. For 0 <= r < 2^k let t = #odd steps among the
first k steps of T(n) = n/2 or (3n+d)/2, and y = T^k(r). Checks, for every r:
  (A) y - 3^t == T^k(r - 2^k)  (literal iteration on the negative integer; k <= KLIT)
  (B) 0 <= y < 3^t             (least nonnegative representative; d = 1 and d = -1)
and per layer t: L_{k,t} = #distinct y, against cap_{k,t} = min(C(k,t), 2*3^(t-1)) (t>0), 1 (t=0).
Usage: python3 -I step1.py KMAX [d] [KLIT]
"""

import math
import sys


def T(n: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + d) // 2


def main() -> None:
    kmax = int(sys.argv[1])
    d = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    klit = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    cur: list[tuple[int, int]] = [(0, 0)]  # index r -> (t, y) at depth k
    first_loose = None
    print(f"# world 3x{d:+d}")
    print("k N_k R_k cap_sum viol_B loose_layers")
    for k in range(1, kmax + 1):
        nxt: list[tuple[int, int]] = []
        for eps in (0, 1):  # r < 2^(k-1) then r + 2^(k-1)
            for t, y in cur:
                yy = y + eps * 3**t
                nxt.append((t, yy // 2) if yy % 2 == 0 else (t + 1, (3 * yy + d) // 2))
        cur = nxt
        if k <= klit:  # literal check of (A) and of the incremental table
            for r in range(2**k):
                x, xn, tt = r, r - 2**k, 0
                for _ in range(k):
                    tt += x % 2
                    x, xn = T(x, d), T(xn, d)
                assert (tt, x) == cur[r], (k, r)
                assert x - 3**tt == xn, (k, r)
        viol = sum(1 for t, y in cur if not (0 <= y < 3**t))
        by_t: dict[int, set[int]] = {}
        for t, y in cur:
            by_t.setdefault(t, set()).add(y)
        n_k = sum(len(s) for s in by_t.values())
        r_k = len({(t, y % 3**t) for t, y in cur})
        caps = {t: (1 if t == 0 else min(math.comb(k, t), 2 * 3 ** (t - 1))) for t in range(k + 1)}
        loose = [t for t in range(k + 1) if len(by_t.get(t, ())) != caps[t]]
        if loose and first_loose is None:
            first_loose = k
        print(k, n_k, r_k, sum(caps.values()), viol, ",".join(map(str, loose)))
        if k == kmax:
            print("# per-layer at k=KMAX: t L C(k,t) 2*3^(t-1) slack")
            for t in range(k + 1):
                L = len(by_t.get(t, ()))
                print(f"#  {t} {L} {math.comb(k, t)} {2 * 3 ** max(t - 1, 0) if t else 1} {caps[t] - L}")
    print("# first k with a loose layer:", first_loose)


if __name__ == "__main__":
    main()
