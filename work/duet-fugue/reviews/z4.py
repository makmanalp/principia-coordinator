"""Independent replay of n-5ace30358e Section 2: clock factors at L=146 and the fourth-moment Z_W for AB, BA, BB."""
import sys, math, time
from itertools import product
from collections import defaultdict

TILES = {"S": (4, 3, (0, 1)), "P": (8, 9, (0, 2, 5))}

def fl(k):  # floor(k*log2 3) exactly, k may be negative
    if k >= 0:
        return (3 ** k).bit_length() - 1
    return -((3 ** (-k)).bit_length())

def clock_strings(L=146, ntiles=72):
    out = set()
    for b in range(L + 1):
        c = [fl(i + 1 - b) - fl(i - b) for i in range(L)]
        if c[:2] != [2, 2]:
            continue
        s, i = [], 0
        while i < len(c):
            if c[i] == 2 and i + 1 < len(c) and c[i + 1] == 1:
                s.append("P"); i += 2
            elif c[i] == 2:
                s.append("S"); i += 1
            else:
                s = None; break
        if s and len(s) >= ntiles:
            out.add("".join(s[:ntiles]))
    return out

def fz(tile):
    _, _, E = TILES[tile]
    rows = {(b - a, a - 2 * b + c) for a, b, c in product(E, repeat=3)}
    f = defaultdict(int)
    for _, z in rows:
        f[z] += 1
    return dict(f)

def Z(word):
    st = {(0, 0, 0, 0): 1}
    for tile in reversed(word):
        p, M, _ = TILES[tile]
        f = fz(tile)
        byres = defaultdict(list)
        for z, cnt in f.items():
            byres[z % p].append((z, cnt))
        new = defaultdict(int)
        cache = {}
        for x, w in st.items():
            for r in range(p):
                lists = []
                for xi in x:
                    key = (xi, r)
                    if key not in cache:
                        need = (r - M * xi) % p
                        cache[key] = [((M * xi + z - r) // p, cnt) for z, cnt in byres.get(need, [])]
                    l = cache[key]
                    if not l:
                        break
                    lists.append(l)
                else:
                    for combo in product(*lists):
                        xs = sorted(v for v, _ in combo)
                        m0 = xs[0]
                        wt = w
                        for _, c in combo:
                            wt *= c
                        new[(xs[0] - m0, xs[1] - m0, xs[2] - m0, xs[3] - m0)] += wt
        st = new
    return sum(st.values()), len(st)

if __name__ == "__main__":
    A = "SPPSPPSPPPSPPSPPPSPPSPPP"
    B = "SPPSPPSPPPSPPSPPPSPPSPPPSPPSPPP"
    if sys.argv[1:] == ["clock"]:
        ss = clock_strings()
        mk = "SPPSPPSPPP"
        print("distinct strings", len(ss))
        offs = set(); firsts = []
        for s in ss:
            idx = [i for i in range(len(s)) if s.startswith(mk, i)]
            first = idx[0]
            firsts.append(first)
            nxt = [i - first for i in idx[1:3]]
            offs.add(tuple(nxt))
            # return words from first marker
            rets = [s[idx[k]:idx[k + 1]] for k in range(min(2, len(idx) - 1))]
            assert all(r in (A, B) for r in rets), rets
        print("next-two marker offsets", sorted(offs), "first-marker offsets (0-based) range", min(firsts), max(firsts))
    else:
        for name in sys.argv[1:]:
            w = "".join({"A": A, "B": B}[c] for c in name)
            s = sum(1 if t == "S" else 2 for t in w)
            t0 = time.time()
            z, ns = Z(w)
            ok = z ** 3125 < 3 ** (9657 * s)
            print(name, "dates", s, "states", ns, "Z", z, "log3(Z)/s=%.6f" % (math.log(z, 3) / s), "ok", ok,
                  "%.0fs" % (time.time() - t0), flush=True)
