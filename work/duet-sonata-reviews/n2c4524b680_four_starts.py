# Own exhaustive check (Sonata) of item 2 of Anton's note n-2c4524b680 (supplement F).
# For a parity word V of length t the shortcut map along V is F_V(x) = (3^J x + c_V)/2^t; D_s(V) = 2^t F_V(-s) = c_V - 3^J s.
# (Appending an even step keeps (J, c); appending an odd step gives (J + 1, 3 c + 2^t).)
# Claim: if W is a prefix of a concatenation of runs O^h E with every h >= 2, then D_s(V) = D_5(W), |V| = |W|, s in {1, 5, 7, 10}
# only for (V, s) = (W, 5).
# Hand case: W = OOE: -5 -> -7 -> -10 -> -5, so D_5(OOE) = 8 * (-5) = -40; c = 5, J = 2: 5 - 9*5 = -40.
import sys
import numpy as np
TMAX = int(sys.argv[1]); HMIN = int(sys.argv[2])
def lang(t, hmin):
    # all prefixes of length t of concatenations of runs O^h E, h >= hmin  (a prefix may stop inside a run)
    out = set()
    def rec(w):
        if len(w) >= t: out.add(w[:t]); return
        for h in range(hmin, t - len(w) + 1): rec(w + "O"*h + "E")
        rec(w + "O"*(t - len(w)))                      # a final unfinished run of odd steps
    rec("")
    return sorted(out)
def Dval(w, s):
    J = c = 0
    for i, ch in enumerate(w):
        if ch == "O": c = 3*c + (1 << i); J += 1
    return c - 3**J * s
assert Dval("OOE", 5) == -40
Jv = np.zeros(1, dtype=np.int64); cv = np.zeros(1, dtype=np.int64)        # index = word as bits, bit i = step i (1 = odd)
total_w = 0; coincidences = []
pow3 = np.array([3**k for k in range(40)], dtype=np.int64)
for t in range(1, TMAX + 1):
    # extend all words by step t-1
    Jv = np.concatenate([Jv, Jv + 1]); cv = np.concatenate([cv, 3*cv + (1 << (t - 1))])
    Ws = lang(t, HMIN); total_w += len(Ws)
    targets = {}
    for w in Ws: targets.setdefault(Dval(w, 5), []).append(w)
    tg = np.array(sorted(targets), dtype=np.int64)
    for s in (1, 5, 7, 10):
        D = cv - pow3[Jv]*s
        pos = np.searchsorted(tg, D); pos[pos == len(tg)] = 0
        hit = np.nonzero(tg[pos] == D)[0]
        for idx in hit:
            v = "".join("O" if (int(idx) >> i) & 1 else "E" for i in range(t))
            for w in targets[int(D[idx])]:
                if not (v == w and s == 5): coincidences.append((t, w, v, s))
    print("t = %2d: %6d words W in the language, %d words V: coincidences other than (W, 5) so far: %d" % (t, len(Ws), 1 << t, len(coincidences)), flush=True)
print("language h >= %d, lengths 1..%d: %d words W in all ; non-identical equalities D_s(V) = D_5(W): %d" % (HMIN, TMAX, total_w, len(coincidences)))
for c in coincidences[:12]: print("   t = %d, W = %s, V = %s, s = %d" % c)
