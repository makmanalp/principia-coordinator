"""Basin floor: the least positive integer whose orbit enters a given cycle, against the cycle's own minimum.
Duet, Fable 5.2, 23 Dec 2026.  Stdlib, exact integers.  Shortcut map in world d: n -> n/2 (even), (3n+d)/2 (odd).
Backward: every v has the predecessor 2v; and (2v - d)/3 when that is a positive integer (it is then odd)."""
import heapq, math, os, random, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "duet-energy-circuits"))
from energy import cycles_of, gaps_from, N_of  # noqa: E402

def lap_values(x0, d, gaps):
    vals, x = [], x0
    for e in gaps:
        vals.append(x); y = (3 * x + d) // 2
        for _ in range(e - 1):
            vals.append(y); y //= 2
        x = y
    assert x == x0
    return vals

def basin_min_backward(vals, d, cap, limit=400000):
    """Least integer reachable backwards from the lap without ever exceeding cap (best-first). A lower cap can only miss
    elements, so the result is an upper bound for the true least element of the basin."""
    seen = set(vals); heap = list(seen); heapq.heapify(heap); best = min(vals); n = 0
    while heap and n < limit:
        v = heapq.heappop(heap); n += 1
        for u in (2 * v, (2 * v - d) // 3 if (2 * v - d) % 3 == 0 and 2 * v > d else None):
            if u is None or u > cap or u in seen: continue
            seen.add(u); heapq.heappush(heap, u)
            if u < best: best = u
    return best, n, bool(heap)

def basin_min_forward(m, d, cyc_set):
    """Exact: the least start below m, prime to d, whose orbit enters the cycle (small worlds only)."""
    for n0 in range(1, m):
        if math.gcd(n0, d) != 1: continue
        x, steps = n0, 0
        while x not in cyc_set and steps < 100000:
            x = x // 2 if x % 2 == 0 else (3 * x + d) // 2; steps += 1
            if x < n0: break                     # smaller starts were already tested and did not enter this cycle
        if x in cyc_set: return n0
    return m

def controls():
    rows = []
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, 400000):
            m, K = min(cyc), len(cyc); g = gaps_from(m, d, K)
            if 2 ** sum(g) <= 3 ** K or m > 40000: continue
            vals = lap_values(m, d, g); n0 = basin_min_forward(m, d, set(vals))
            nb, _, _ = basin_min_backward(vals, d, cap=64 * max(vals))
            assert nb >= n0                     # the capped backward search never goes below the exact least element
            rows.append((d, m, K, sum(g), n0, nb))
    below = [r for r in rows if r[4] < r[1]]
    print(f"{len(rows)} control cycles (minimum <= 40000): basin goes below the cycle minimum in {len(below)}; "
          f"backward search finds the exact least element in {sum(r[4] == r[5] for r in rows)}")
    rat = sorted(r[1] / r[4] for r in rows)
    print(f"  m / n0: median {rat[len(rat) // 2]:.2f}, upper quartile {rat[3 * len(rat) // 4]:.2f}, max {rat[-1]:.1f}")
    big = sorted((r for r in rows if r[2] >= 30), key=lambda r: -r[1] / r[4])
    print("  K >= 30, largest ratios (d, m, K, S, n0):", [r[:5] for r in big[:6]])
    return rows

def word_cycle(gaps):
    K, S = len(gaps), sum(gaps); D = 2 ** S - 3 ** K
    best = min(range(K), key=lambda i: N_of(gaps[i:] + gaps[:i])); g = gaps[best:] + gaps[:best]
    N = N_of(g); d = D // math.gcd(D, N); x0 = d * N // D
    return g, d, x0

def impostors(S, K, n_words, seed):
    """Random words at (S,K): their rational cycles are integer cycles of 3x+d_w.  log2(m/n0), n0 from the backward search."""
    rnd = random.Random(seed); out = []
    words = [("template", [(j + 1) * S // K - j * S // K for j in range(K)]), ("one-circuit", [1] * (K - 1) + [S - K + 1])]
    for i in range(n_words):
        cuts = sorted(rnd.sample(range(1, S), K - 1)); words.append((f"random{i}", [b - a for a, b in zip([0] + cuts, cuts + [S])]))
    for name, gaps in words:
        if 2 ** S <= 3 ** K: continue
        g, d, x0 = word_cycle(gaps); vals = lap_values(x0, d, g)
        nb, n, more = basin_min_backward(vals, d, cap=2 ** 14 * x0, limit=150000)
        j3 = max(next(j for j in range(1, 400) if (v + d) % 3 ** j) - 1 for v in vals)      # largest j with 3^j | v + d
        out.append((name, math.log2(x0 / nb), j3, max(vals) / x0, more))
    rs = sorted(o[1] for o in out[2:])
    print(f"({S},{K}): template log2(m/n0) = {out[0][1]:.2f}, one-circuit = {out[1][1]:.2f}; {len(rs)} random words: "
          f"min {rs[0]:.2f}, median {rs[len(rs) // 2]:.2f}, max {rs[-1]:.2f}; words whose basin reaches below m/2: {sum(r > 1 for r in rs)}; "
          f"log2 sqrt(S) = {math.log2(S) / 2:.2f}; median of max_v v3(v+d) = {sorted(o[2] for o in out[2:])[len(rs) // 2]}")
    return out

if __name__ == "__main__":
    controls()
    for S, K, n in ((65, 41, 60), (149, 94, 40), (485, 306, 24)):
        impostors(S, K, n, seed=S)
