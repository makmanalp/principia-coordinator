#!/usr/bin/env python3
"""World sweep for the directions survey (Dingus90, backlog #197). Stdlib, exact integers.

Worlds: T(n) = n/2 (n even), (q*n + d)/2 (n odd), on nonzero integers.
  q = 3, d in {1,-1,5,-5,7,-7,11,-11,13,-13}; and q = 5, d = 1 (divergence control).
Tests
  A  cycles (found from all starts 0 < |n| <= R), basin shares, floor constant share*min/|d|
  B  pending share at clock c*log2(n) for the label "shares the fate of 1" (random starts near 2^40)
  C  owner lines 4244 / 4575 transported to world d: S_d(t) = d*S0 + S1*t, arms S and 9S - d:
     different fate / same fate & merged at one clock / same fate & never equal at one clock
Usage: python3 -I sweep.py [A|B|C|all] [nsample]
"""
import sys, random, math

WORLDS = [(3,1),(3,-1),(3,5),(3,-5),(3,7),(3,-7),(3,11),(3,-11),(3,13),(3,-13),(5,1)]
BIG = 1 << 400

def step(x, q, d):
    return x >> 1 if x % 2 == 0 else (q*x + d) >> 1

class World:
    def __init__(self, q, d, R=3000):
        self.q, self.d = q, d
        self.cyc = {}      # element -> canonical id (element of least |x|)
        self.length = {}   # id -> length
        self.fate_cache = {}
        for n in list(range(1, R+1)) + list(range(-R, 0)):
            self.fate(n)
    def fate(self, n):
        """(cycle id or None if escaped, steps to enter the cycle, min |x| on the way)."""
        q, d, cyc, cache = self.q, self.d, self.cyc, self.fate_cache
        x, k, lo = n, 0, abs(n)
        seen = {}
        path = []
        while True:
            if x in cyc:
                cid = cyc[x]; break
            if abs(x) > BIG:
                cid = None; break
            if abs(x) < 4096:
                if x in seen:           # new cycle
                    c = path[seen[x]:]
                    c = [y for y in c]
                    cid = min(c, key=lambda y: (abs(y), y))
                    # the cycle may include large elements not recorded in seen; rebuild exactly
                    full = [x]; y = step(x, q, d)
                    while y != x:
                        full.append(y); y = step(y, q, d)
                    cid = min(full, key=lambda y: (abs(y), y))
                    for y in full: cyc[y] = cid
                    self.length[cid] = len(full)
                    return self.fate(n)
                seen[x] = len(path)
            path.append(x)
            x = step(x, q, d); k += 1
            if abs(x) < lo: lo = abs(x)
        return cid, k, lo

def testA(ns):
    print("## A. cycles and basins (all starts 1..65536; share = natural share of positive starts)")
    print("world | cycle min (len) | share of n<=2^16 | share at 2^40 sample | share*|min|/|d|")
    for q, d in WORLDS:
        W = World(q, d)
        cnt = {}; N = 1 << 16
        for n in range(1, N+1):
            c, k, lo = W.fate(n); cnt[c] = cnt.get(c, 0) + 1
        rng = random.Random(90); cnt2 = {}
        for _ in range(ns):
            n = rng.randrange(1 << 40, 1 << 41)
            c, k, lo = W.fate(n); cnt2[c] = cnt2.get(c, 0) + 1
        f1 = W.fate(1)[0]
        for c in sorted(cnt, key=lambda c: (c is None, abs(c) if c is not None else 0)):
            s1 = cnt[c]/N; s2 = cnt2.get(c, 0)/ns
            if c is None:
                print(f"{q}x{d:+d} | escapes (|x| > 2^400) | {s1:.4f} | {s2:.4f} | -")
            else:
                tag = " <- fate of 1" if c == f1 else ""
                print(f"{q}x{d:+d} | {c} ({W.length[c]}){tag} | {s1:.4f} | {s2:.4f} | {s1*abs(c)/abs(d):.3f}")
    print()

def testB(ns):
    print("## B. pending share at clock c*log2(n): starts near 2^40 not yet in the cycle that 1 falls into")
    cs = [4, 6, 8, 10, 14, 30]
    print("world | fate of 1 | " + " | ".join(f"c={c}" for c in cs) + " | never | never, n coprime to d")
    for q, d in WORLDS:
        W = World(q, d); f1 = W.fate(1)[0]
        rng = random.Random(91)
        pend = [0]*len(cs); never = 0; ncop = 0; never_cop = 0
        for _ in range(ns):
            n = rng.randrange(1 << 40, 1 << 41)
            c, k, lo = W.fate(n)
            L = math.log2(n)
            cop = math.gcd(n, abs(d)) == 1
            ncop += cop
            if c != f1:
                never += 1; never_cop += cop
                for i in range(len(cs)): pend[i] += 1
            else:
                for i, cc in enumerate(cs):
                    if k > cc*L: pend[i] += 1
        print(f"{q}x{d:+d} | {f1} | " + " | ".join(f"{p/ns:.4f}" for p in pend) + f" | {never/ns:.4f} | {never_cop/max(ncop,1):.4f}")
    print()

LINES = {"4244": (833545882162, 1174136684544), "4575": (18796399847218, 37572373905408)}

def pair_class(W, a, b):
    """'diff' (different fates), 'merged' (equal at one common clock), 'lag' (same fate, never equal at a common clock)."""
    q, d = W.q, W.d
    ca, ka, _ = W.fate(a); cb, kb, _ = W.fate(b)
    if ca != cb or ca is None: return "diff"
    x, y = a, b
    n = max(ka, kb) + W.length[ca] + 1
    for _ in range(n):
        if x == y: return "merged"
        x = step(x, q, d); y = step(y, q, d)
    return "merged" if x == y else "lag"

def testC(nt):
    print(f"## C. owner lines transported to world d, t = 0..{nt-1}: arms S = d*S0 + S1*t and 9S - d")
    print("world | line | len of the cycle 1 falls into | different fate | merged (one clock) | same fate, never one clock | lag share of same-fate")
    for q, d in WORLDS:
        if q != 3: continue
        W = World(q, d); f1 = W.fate(1)[0]
        for name, (S0, S1) in LINES.items():
            c = {"diff": 0, "merged": 0, "lag": 0}
            for t in range(nt):
                S = d*S0 + S1*t
                if S == 0: continue
                c[pair_class(W, S, 9*S - d)] += 1
            tot = sum(c.values()); same = c["merged"] + c["lag"]
            print(f"3x{d:+d} | {name} | {W.length[f1]} | {c['diff']/tot:.3f} | {c['merged']/tot:.3f} | {c['lag']/tot:.3f} | {c['lag']/max(same,1):.3f}")
    print()

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    ns = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    if which in ("A", "all"): testA(ns)
    if which in ("B", "all"): testB(ns)
    if which in ("C", "all"): testC(min(ns, 3000))
