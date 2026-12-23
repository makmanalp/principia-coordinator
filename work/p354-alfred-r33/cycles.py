"""Pandoro354: world controls for part 33 (n-2f84355760). Own code, written from the statement.
Enumerates positive cycles of T_d(n) = n/2, (3n+d)/2 and tests the part-33 mechanism on each."""
import math
from math import gcd, log, log2

LN2, LN3 = log(2), log(3)
C = 1 / (2 * LN2)

def find_cycles(d: int, xmax: int, cap: int = 10**14, steps: int = 20000) -> list[list[int]]:
    cyc: dict[int, list[int]] = {}
    known: set[int] = set()
    for x0 in range(1, xmax + 1, 2):
        seen: dict[int, int] = {}
        n, k = x0, 0
        while n not in seen and n not in known and 0 < n < cap and k < steps:
            seen[n] = k
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            k += 1
        if n in seen:
            c = [n]
            y = n // 2 if n % 2 == 0 else (3 * n + d) // 2
            while y != n:
                c.append(y)
                y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
            mn = min(c)
            if mn not in cyc:
                cyc[mn] = c
            known.update(c)
        known.update(seen)
    return list(cyc.values())

def analyse(states: list[int], d: int) -> dict:
    """states: one lap of shortcut states. Returns the part-33 quantities."""
    m, M = min(states), max(states)
    i0 = states.index(m)
    st = states[i0:] + states[:i0]
    # odd states in travel order and their gaps e (number of halvings incl. the one in (3x+d)/2)
    odds, es = [], []
    j = 0
    L = len(st)
    while j < L:
        x = st[j]
        assert x % 2 == 1
        y = 3 * x + d
        e = 0
        while y % 2 == 0:
            y //= 2; e += 1
        odds.append(x); es.append(e)
        # advance: (3x+d)/2 then halvings: total e states consumed
        j += e
    K, S = len(odds), sum(es)
    t = [0]
    for e in es[:-1]:
        t.append(t[-1] + e)
    # v_i = i S/K - t_i, kept as integers K*v
    Kv = [i * S - K * t[i] for i in range(K)]
    r0 = min(range(K), key=lambda i: Kv[i])
    # rotate so min at 0
    odds = odds[r0:] + odds[:r0]; es = es[r0:] + es[:r0]
    t = [0]
    for e in es[:-1]:
        t.append(t[-1] + e)
    Kv = [i * S - K * t[i] for i in range(K)]
    assert min(Kv) == 0 == Kv[0]
    W = max(Kv) / K
    h = [kv // K for kv in Kv]
    g = gcd(S, K)
    P = max(odds)
    out = dict(d=d, K=K, S=S, g=g, m=m, M=M, P=P, W=W, levels=max(h) + 1, odds=odds, es=es, h=h,
               ratio=M / m, Lam=sum(log(1 + d / (3 * x)) for x in odds), mono=None, Y=None, D=None)
    out["sec1"] = abs(W - log2(P / min(odds))) <= abs(out["Lam"]) / LN2 + 1e-9
    if max(h) <= 2 and g == 1:
        F = [2 ** (2 - hh) for hh in h]
        Yt = [F[i] * odds[i] for i in range(K)]
        rank = [(i * S) % K for i in range(K)]
        Y = [0] * K; Fr = [0] * K
        for i in range(K):
            Y[rank[i]] = Yt[i]; Fr[rank[i]] = F[i]
        Yext = Y + [2 * Y[0]]
        D = [Yext[j + 1] - Yext[j] for j in range(K)]
        out.update(Y=Y, D=D, F=Fr, mono=all(x > 0 for x in D))
        # recurrence check 2^{floor((j+S)/K)} D_{Tj} = 3 D_j + d (F_{j+1} - F_j), F_K = 2F_0
        Fe = Fr + [2 * Fr[0]]
        out["rec"] = all(2 ** ((j + S) // K) * D[(j + S) % K] == 3 * D[j] + d * (Fe[j + 1] - Fe[j]) for j in range(K))
    return out

def sec4(o: dict) -> tuple[bool, float]:
    """Part 33 section 4 inequality, scaled by d: |z_{i+q}-z_i| <= (pq/K)(dC/4 + lam*range z) + d(pq/(3K))(2/p+2/q+2/K)."""
    K, S, d = o["K"], o["S"], o["d"]
    if K < 2 or o["Y"] is None:
        return True, 0.0
    q = pow(S, -1, K); p = K - q
    lam = math.exp(o["Lam"] / K) - 1
    # dates i -> rank iS mod K, z_i = Y_rank 2^{-rank/K}/4
    z = [o["Y"][(i * S) % K] * 2 ** (-((i * S) % K) / K) / 4 for i in range(K)]
    rng = max(z) - min(z)
    rng_bd = d * (3 * K + 1) / 12
    bound = (p * q / K) * (d * C / 4 + lam * rng) + d * (p * q / (3 * K)) * (2 / p + 2 / q + 2 / K)
    worst = max(abs(z[(i + q) % K] - z[i]) - bound for i in range(K))
    return (worst <= 1e-9 * max(z)) and rng <= rng_bd + 1e-9, worst

if __name__ == "__main__":
    import sys
    DMAX, XMAX = int(sys.argv[1]), int(sys.argv[2])
    rows = []
    for d in range(-DMAX, DMAX + 1):
        if d % 2 == 0 or d % 3 == 0:
            continue
        for c in find_cycles(d, XMAX):
            if gcd(*c) != 1 if len(c) > 1 else c[0] != 1 and gcd(c[0], d) != 1:
                continue
            o = analyse(c, d)
            if o["K"] < 2:
                continue
            rows.append(o)
    print(f"worlds |d|<={DMAX}, starts<={XMAX}: {len(rows)} primitive cycles with K>=2")
    print("sec1 |W-log2(P/m)|<=|Lam|/ln2 failures:", sum(1 for o in rows if not o["sec1"]))
    three = [o for o in rows if o["Y"] is not None]
    print("three-level (W<3), g=1 cycles:", len(three), " recurrence failures:", sum(1 for o in three if not o["rec"]))
    for dd in (1, -1):
        sub = [o for o in three if o["d"] == dd]
        print(f"  d={dd}: {len(sub)} three-level cycles, monotone in all: {all(o['mono'] for o in sub)}",
              [(o['K'], o['S'], o['m'], o['levels']) for o in sub])
    nonmono = [o for o in three if not o["mono"]]
    print("  non-monotone three-level cycles:", len(nonmono), " all have |d|>1:", all(abs(o['d']) > 1 for o in nonmono))
    lv2 = [o for o in three if o["levels"] == 3]
    small = [o for o in lv2 if o["ratio"] < 6]
    print(f"three-level cycles with level 2 present: {len(lv2)}; of these with M/m<6: {len(small)}; "
          f"monotone among the M/m<6 ones: {sum(1 for o in small if o['mono'])}")
    mono_lv2 = [o for o in lv2 if o["mono"]]
    print(f"monotone level-2 cycles: {len(mono_lv2)}; all with P>4m: {all(o['P'] > 4*o['m'] for o in mono_lv2)}; "
          f"min M/m among them: {min((o['ratio'] for o in mono_lv2), default=None)}")
    for o in sorted(mono_lv2, key=lambda o: o['ratio'])[:6]:
        print(f"   d={o['d']} K={o['K']} S={o['S']} m={o['m']} P={o['P']} M/m={o['ratio']:.4f} P-4m={o['P']-4*o['m']} P mod4={o['P']%4}")
    # Low-ratio cycles overall: where does the part-33 chain stop?
    lows = sorted([o for o in rows if o["ratio"] < 6 and o["d"] > 0], key=lambda o: o["ratio"])
    stop = {"one level (W<1)": 0, "two levels (1<=W<2): part 29 input": 0, "three levels, non-monotone (|d|>1 forcing)": 0, "W>=3": 0, "g>1": 0}
    for o in lows:
        if o["g"] > 1: stop["g>1"] += 1
        elif o["W"] < 1: stop["one level (W<1)"] += 1
        elif o["W"] < 2: stop["two levels (1<=W<2): part 29 input"] += 1
        elif o["W"] < 3: stop["three levels, non-monotone (|d|>1 forcing)"] += 1 if not o["mono"] else 0
        else: stop["W>=3"] += 1
    print(f"positive-d cycles with M/m<6: {len(lows)}; where the part-33 chain stops: {stop}")
    s4 = [sec4(o) for o in three if o["d"] > 0 and o["Lam"] > 0]
    print(f"sec4 inequality (scaled by d) on {len(s4)} three-level positive-d cycles: failures {sum(1 for ok, _ in s4 if not ok)}")
    # W>=3 cycles with M/m<6? (ratio step: W<3 needs Lam small)
    w3 = [o for o in lows if o["W"] >= 3]
    for o in w3[:5]:
        print(f"   W>=3 with M/m<6: d={o['d']} K={o['K']} M/m={o['ratio']:.3f} W={o['W']:.3f} Lam={o['Lam']:.3f} dK/(3m)={o['d']*o['K']/(3*o['m']):.3f}")
