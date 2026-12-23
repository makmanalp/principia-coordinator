"""Basin floor on flat words: moves in {0,..,c} from the even template (gaps up to c+2). Uses basin.py."""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from basin import word_cycle, lap_values, basin_min_backward  # noqa: E402

def flat_word(S, K, c, rnd):
    a = [j * S // K for j in range(K)]; mu = [0] * K
    for j in range(1, K):                       # a mark may sit up to c places early, keeping the times strictly increasing
        lo = a[j] - c; prev = a[j - 1] - mu[j - 1]
        mu[j] = rnd.randint(0, min(c, a[j] - prev - 1)) if a[j] - prev - 1 > 0 else 0
        assert a[j] - mu[j] > prev and a[j] - mu[j] >= lo
    t = [a[j] - mu[j] for j in range(K)]
    return [t[j + 1] - t[j] for j in range(K - 1)] + [S - t[-1]]

if __name__ == "__main__":
    for S, K, n in ((149, 94, 40), (485, 306, 24), (1539, 971, 10)):
        for c in (1, 2, 4):
            rnd = random.Random(1000 * c + S); res = []
            for _ in range(n):
                g, d, x0 = word_cycle(flat_word(S, K, c, rnd)); vals = lap_values(x0, d, g)
                nb, _, more = basin_min_backward(vals, d, cap=2 ** 12 * max(vals), limit=120000)
                res.append((math.log2(x0 / nb), max(vals) / x0, sum(e >= 3 and e % 2 for e in g)))
            r = sorted(x[0] for x in res)
            print(f"({S},{K}) moves <= {c}: {n} words, log2(m/n0): min {r[0]:.2f}, median {r[len(r) // 2]:.2f}, max {r[-1]:.2f}; "
                  f"median max/min {sorted(x[1] for x in res)[n // 2]:.1f}; median count of odd gaps >= 3: {sorted(x[2] for x in res)[n // 2]}; "
                  f"log2 sqrt(S) = {math.log2(S) / 2:.2f}", flush=True)
