"""Independent exact replay of svenullrich's finite inverse-tree barrier (n-299637ce70).

Written from the statement only (his script is data, not run).  Map S(x) = (q x + 1)/2^e, q in {3, 5}.
Family: N = (q-1) q^(m-1), W a positive multiple of q with q^L W = 1 + 2^N (q-2) mod 2^(N+1) (q-2),
Y = (q^L W - 1)/(2^N (q-2)).  Claimed start: q=3: 2^(L-1) W - 1 (reversed gaps N-1, 2, 1, ...);
q=5: (2^L W - 1)/3 (reversed gaps N+1, 1, ...).

Exact search: breadth-first over Y's inverse tree, keeping every node of excess E - k <= cap (k = depth,
E = halvings).  Parents x = (2^e y - 1)/q only exist for units y, and the excess never decreases going up,
so the kept set is exactly the set of all depth-<=Lmax nodes of excess <= cap.  Hence:
  * the least unit excess at depth k is exact whenever it is <= cap;
  * a pruned node at depth k has price 2^E/q^k >= 2^(k+cap+1)/q^k >= 2^(Lmax+cap+1)/q^Lmax;
  * a pruned node has value x > 2^(cap+1) ((2/q)^Lmax Y - 1/(q-2)), from the identity
        q^k x = 2^E Y - sum_{i=1..k} q^(i-1) 2^(E - E_i),   E_i >= i  (proved below in README).
Both bounds are checked against the best kept node, so global price / integer minimality over depths
0..Lmax is certified with no assumption on the pruned part.  Computed, stdlib; nothing Lean-checked.

Usage: python3 -I barrier.py q m L cap [Wshift]
  Wshift = j uses W + j*q*2^(N+1)*(q-2) (another member of the family).  L may be given as 'xN' (e.g. 10N).
"""

from __future__ import annotations

import sys
import time
from fractions import Fraction


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def fwd(q: int, x: int) -> tuple[int, int]:
    a = q * x + 1
    e = v2(a)
    return a >> e, e


def family(
    q: int, m: int, L: int, wshift: int = 0, nover: int | None = None
) -> tuple[int, int, int]:
    N = (q - 1) * q ** (m - 1) if nover is None else nover
    M = (1 << (N + 1)) * (q - 2)
    t = 1 + (1 << N) * (q - 2)
    # W = q w, q^(L+1) w = t mod M
    w = t * pow(q ** (L + 1), -1, M) % M
    W = q * w + wshift * q * M
    assert W > 0 and W % q == 0 and (q**L * W - t) % M == 0
    num = q**L * W - 1
    den = (1 << N) * (q - 2)
    assert num % den == 0
    Y = num // den
    assert Y % 2 == 1 and Y % q != 0
    return N, W, Y


def claimed_start(q: int, L: int, W: int) -> int:
    if q == 3:
        return (W << (L - 1)) - 1
    v = (W << L) - 1
    assert v % 3 == 0
    return v // 3


def run(
    q: int, m: int, L: int, cap: int, wshift: int = 0, nover: int | None = None
) -> dict:
    t0 = time.time()
    N, W, Y = family(q, m, L, wshift, nover)
    s = N - 1 if q == 3 else N
    x0 = claimed_start(q, L, W)
    out: dict = dict(q=q, m=m, N=N, L=L, cap=cap, W=W, Ybits=Y.bit_length(), s=s)

    # (2) forward replay of the start
    path = [x0]
    gaps = []
    x = x0
    for _ in range(L):
        assert x % q != 0, "start path hits a nonunit"
        x, e = fwd(q, x)
        gaps.append(e)
        path.append(x)
    out["start_reaches_Y"] = x == Y
    # pruned-price horizon: pruned nodes at depth l are dearer than the start iff
    # 2^(l+cap+1)/q^l > 2^(L+s)/q^L; list the depths where that fails (uncertified for price)
    unc = [l for l in range(L + 1) if 2 ** (l + cap + 1) * q**L <= 2 ** (L + s) * q**l]
    out["price_uncertified_depths_if_pruned"] = (
        f"{unc[0]}..{unc[-1]}" if unc else "none"
    )
    out["start_reaches_Y_early"] = any(p == Y for p in path[:-1])
    rev = gaps[::-1]  # reversed gaps read from Y
    out["rev_gaps_head"] = rev[:6]
    exp_rev = [N - 1, 2] + [1] * (L - 2) if q == 3 else [N + 1] + [1] * (L - 1)
    out["rev_gaps_as_claimed"] = rev == exp_rev
    out["start_excess"] = sum(gaps) - L
    yk = path[::-1]  # yk[k] = ancestor of Y at depth k on the start's path (yk[0] = Y)

    # (3) exact capped tree
    level: dict[int, int] = {Y: 0}
    minunit: list[int | None] = [0]
    argmin: list[list[int]] = [[Y]]
    nodes = 1
    best_price: tuple[Fraction, int, int] | None = None  # (price, depth, x) over units
    best_int: tuple[int, int] | None = None  # (x, depth) over units
    best_int_all: tuple[int, int] | None = None  # over all nodes incl. nonunits
    tie_price = 0
    maxlevel = 1
    for k in range(1, L + 1):
        nxt: dict[int, int] = {}
        for y, E in level.items():
            if y % q == 0:
                continue
            e = 1
            while (pow(2, e, q) * y) % q != 1:
                e += 1
            per = 2 if q == 3 else 4
            while E + e - k <= cap:
                nxt[((y << e) - 1) // q] = E + e
                e += per
        nodes += len(nxt)
        maxlevel = max(maxlevel, len(nxt))
        units = [(E, x) for x, E in nxt.items() if x % q]
        if units:
            lm = min(E for E, _ in units)
            minunit.append(lm - k)
            argmin.append(sorted(x for E, x in units if E == lm))
            for E, x in units:
                p = Fraction(2**E, q**k)
                if best_price is None or p < best_price[0]:
                    best_price, tie_price = (p, k, x), 1
                elif p == best_price[0]:
                    tie_price += 1
                if best_int is None or x < best_int[0]:
                    best_int = (x, k)
        else:
            minunit.append(None)
            argmin.append([])
        for x in nxt:
            if best_int_all is None or x < best_int_all[0]:
                best_int_all = (x, k)
        level = nxt
    out["nodes"] = nodes
    out["max_level_size"] = maxlevel
    assert best_price is not None and best_int is not None and best_int_all is not None
    # certificates for the pruned part
    pruned_price_lb = Fraction(2 ** (L + cap + 1), q**L)
    pruned_int_lb = Fraction(2 ** (cap + 1)) * (
        Fraction(2**L, q**L) * Y - Fraction(1, q - 2)
    )
    out["best_unit_price_depth"] = best_price[1]
    start_price = Fraction(2 ** (L + s), q**L)
    out["kept_unit_cheaper_than_start"] = best_price[0] < start_price
    out["kept_unit_at_most_start_price_other_than_start"] = (
        best_price[0] <= start_price and best_price[2] != x0
    ) or (best_price[2] == x0 and tie_price > 1)
    out["best_unit_price_is_start"] = best_price[2] == x0 and best_price[1] == L
    out["best_unit_price_unique_among_kept"] = tie_price == 1
    out["price_certified_vs_pruned"] = pruned_price_lb > best_price[0]
    out["best_unit_int_is_start"] = best_int == (x0, L)
    out["best_int_all_is_start"] = best_int_all == (x0, L)
    out["best_int_all"] = (best_int_all[0] == x0, best_int_all[1])
    out["int_certified_vs_pruned"] = pruned_int_lb > best_int_all[0]
    out["start_price_log2"] = float(L + s) - L * 1.584962500721156
    # certified depths: least unit excess exact where <= cap
    cert = [k for k in range(L + 1) if minunit[k] is not None]
    out["certified_depths"] = f"{len(cert)} of {L + 1}" + (
        ""
        if len(cert) == L + 1
        else f", uncertified: {[k for k in range(L + 1) if minunit[k] is None][:10]}..."
    )
    out["min_unit_excess_profile"] = compress(minunit)
    off = [
        k
        for k in range(L + 1)
        if minunit[k] is not None
        and minunit[k] == sum(rev[:k]) - k
        and argmin[k] != [yk[k]]
    ]
    on = [k for k in range(L + 1) if argmin[k] == [yk[k]]]
    out["depths_where_start_path_is_unique_least_unit"] = compress_list(on)
    out["depths_with_other_least_unit_at_same_excess"] = off[:10]
    out["argmin_at_L"] = (
        [("start" if x == x0 else x) for x in argmin[L]]
        if minunit[L] is not None
        else None
    )

    # interval 2 <= k < m: least unit uses k ones, ratio n_k / y_k <= 2^(1-N), y_k >= 2^s n_k
    rows = []
    for k in range(2, m):
        nk = argmin[k]
        if not nk:
            rows.append(
                dict(k=k, ones_min=False, note="depth not certified at this cap")
            )
            continue
        ok_ones = minunit[k] == 0 and len(nk) == 1
        n = nk[0]
        # all-ones ancestor: q n + 1 = 2 * child, k times from Y
        z: int | None = Y
        for _ in range(k):
            if z is None or (2 * z - 1) % q != 0:
                z = None  # the all-ones reverse path does not exist to depth k
                break
            z = (2 * z - 1) // q
        sk = None
        # excess of y_k on start path: sum of reversed gaps up to k minus k
        sk = sum(rev[:k]) - k
        ratio = Fraction(n, yk[k])
        rows.append(
            dict(
                k=k,
                ones_min=ok_ones and z == n,
                min_unit_excess=minunit[k],
                y_excess=sk,
                ratio_le=ratio <= Fraction(1, 2 ** (N - 1)),
                y_ge_2s_n=yk[k] >= 2**s * n,
                log2_ratio=round(n.bit_length() - yk[k].bit_length(), 1),
            )
        )
    out["interval"] = rows
    out["secs"] = round(time.time() - t0, 2)
    return out


def compress(a: list[int | None]) -> str:
    res = []
    i = 0
    while i < len(a):
        j = i
        while j + 1 < len(a) and a[j + 1] == a[i]:
            j += 1
        res.append(f"{i}-{j}:{a[i]}" if j > i else f"{i}:{a[i]}")
        i = j + 1
    return " ".join(res)


def compress_list(a: list[int]) -> str:
    res = []
    i = 0
    while i < len(a):
        j = i
        while j + 1 < len(a) and a[j + 1] == a[j] + 1:
            j += 1
        res.append(f"{a[i]}-{a[j]}" if j > i else f"{a[i]}")
        i = j + 1
    return " ".join(res)


def main() -> None:
    q, m = int(sys.argv[1]), int(sys.argv[2])
    N = (q - 1) * q ** (m - 1)
    Ls = sys.argv[3]
    L = int(Ls[:-1]) * N if Ls.endswith("N") else int(Ls)
    cap = (
        N - 1
        if sys.argv[4] == "s" and q == 3
        else N
        if sys.argv[4] == "s"
        else int(sys.argv[4])
    )
    wshift = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    res = run(q, m, L, cap, wshift)
    for key, val in res.items():
        if key == "W":
            val = f"{val.bit_length()} bits"
        print(f"{key}: {val}")


if __name__ == "__main__":
    main()
