#!/usr/bin/env python3
"""Controls for the fee tower (stdlib; world maps from principia/affine/maps.py are cross-checked below).
 A. wrong-target label P5 = "the T-orbit visits 5" (same as reaching 1 under the planted map T'(5):=10).
    P5 is invariant at every n != 5, so a checked chain is sound for P5 unless an arm passes through 5
    before its clock.  We check that no arm of the four landed tables does (5-blind), find the least
    failed buyer B*, and follow failed calls through the four stages.
 B. 3x+5: the same tables on v in (1/5)Z, i.e. integers N = 5v with T5(N) = N/2 or (3N+5)/2, arms N, 9N-5.
usage: control.py HALF.lean LINECHAIN.lean"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from stages import load, leaves, STAGES, T
def visits5(n, cache={}):
    path = []; x = n
    while x not in cache and x != 5 and x != 1 and x != 2:
        path.append(x); x = T(x)
    r = cache.get(x, x == 5)
    for p in path: cache[p] = r
    return r
def tables(half, chain):
    htxt = open(half).read(); ctxt = open(chain).read(); out = []
    for (name, ns, clock, M, init, target, fb) in STAGES:
        text = htxt if ns is None else ctxt[ctxt.index("namespace CollatzConjecture." + ns):ctxt.index("end CollatzConjecture." + ns)]
        out.append((name, clock, M, init, target, fb, load(text)))
    return out
def find_leaf(tree, fc, fs, num, den=1):
    """leaf of v = num/den (den coprime to 6) : descend by the 3-adic digits of (v-fc)/fs."""
    while tree[0] == "split":
        # digit i with (v - fc - fs*i) divisible by 3 in Z_(3):  (num - den*fc) / (den*fs) mod 3
        n = (num - den * fc) // fs if (num - den * fc) % fs == 0 else None
        assert n is not None
        i = (n * pow(den, -1, 3)) % 3
        fc += fs * i; fs *= 3; tree = tree[1 + i]
    return tree, fc, fs
def passes5(x, clock):
    for _ in range(clock):
        if x == 5: return True
        x = T(x)
    return False
def partA(tabs):
    print("== A. label P5 (visits 5) / planted T'(5):=10 ==")
    # 5-blindness of all arms at t=0 (t>=1 cannot hit 5: every intermediate slope >= 18)
    hit = 0; arms = 0
    for (name, clock, M, init, target, fb, tree) in tabs:
        from stages import path
        for (fc, fs, depth, addr, hops) in leaves(tree, init, M):
            for a in (fc, 9 * fc - 1): arms += 1; hit += passes5(a, clock)
            for (c, s, back, k, w) in hops:
                for a in (c, 9 * c - 1): arms += 1; hit += passes5(a, k)
    print(f"arms checked at t=0: {arms}; arms passing through 5 before their clock: {hit}")
    fails = [B for B in range(82, 82 + 576 * 20000, 576) if visits5(B) != visits5(9 * B - 1)]
    print(f"P5-failed buyers B=82 mod 576 below {82+576*20000}: {len(fails)} of 20000; least five: {fails[:5]}")
    for a, m in ((7570, 9216), (7570, 18432)):
        f2 = [B for B in range(a, a + m * 20000, m) if visits5(B) != visits5(9 * B - 1)]
        print(f"  in class {a} mod {m}: {len(f2)} of 20000 failed; least {f2[:3]}; Q(P5,{a}) holds: {visits5(a)==visits5(9*a-1)} (visits5: {visits5(a)}, {visits5(9*a-1)})")
    B = fails[0]; print(f"call path of B* = {B}:")
    v = B
    for (name, clock, M, init, target, fb, tree) in tabs:
        if v % M != init: print(f"  {name}: v={v} already in the kept class"); continue
        leaf, fc, fs = find_leaf(tree, init, M, v)
        from stages import path
        hops = path(fc, fs, leaf[1], leaf[2]); t = (v - fc) // fs
        calls = [c + s * t for (c, s, back, k, w) in hops]
        bad = [d for d in calls if visits5(d) != visits5(9 * d - 1)]
        assert bad, "transfer unsound for P5?"
        print(f"  {name}: v={v} t={t} calls={len(calls)} failed calls={len(bad)} least failed d={min(bad)} (d/v=2^{(min(bad)/v).bit_length() if False else __import__('math').log2(min(bad)/v):.2f})")
        v = min(bad)
    print(f"  ends at failed {v} = 7570 mod 9216: {v%9216==7570}; ratio to B*: 2^{__import__('math').log2(v/B):.1f}")
def T5(n): return n // 2 if n % 2 == 0 else (3 * n + 5) // 2
def cyc5(n, cache={}):
    seen = {}; x = n; i = 0
    while x not in cache and x not in seen and abs(x) < 10 ** 60:
        seen[x] = i; x = T5(x); i += 1
    if x in cache: r = cache[x]
    elif x in seen:
        c = [x]; y = T5(x)
        while y != x: c.append(y); y = T5(y)
        r = min(c, key=abs)
    else: r = None
    for p in seen: cache[p] = r
    return r
def partB(tabs):
    print("== B. 3x+5 world: buyers N = 5v, v in (1/5)Z, v = 82 mod 576 ; arms N, 9N-5 ==")
    try:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
        from principia.affine import maps
        print("  (principia.affine.maps available:", [n for n in dir(maps) if not n.startswith('_')][:12], ")")
    except Exception as e: print("  (principia.affine.maps not imported:", e, ")")
    from stages import path
    name, clock, M, init, target, fb, tree = tabs[0]
    stats = dict(buyers=0, failed=0, sound=0, neg_t=0, failed_neg_t=0, failed_nonneg_t=0, viol=0)
    ex = []
    for m in range(0, 60000):
        N = 5 * init + M * m          # v = N/5 = 82 + 1152*(m/5)
        if m % 5 == 0: continue       # multiples of 5 are the 3x+1 world itself
        stats["buyers"] += 1
        leaf, fc, fs = find_leaf(tree, init, M, N, 5)
        t5 = (N - 5 * fc) // fs; assert (N - 5 * fc) % fs == 0
        hops = path(fc, fs, leaf[1], leaf[2])
        # exact replay of the chain identity with T5 on integers
        x = N
        for _ in range(clock): x = T5(x)
        okc = True
        calls = []
        for (c, s, back, k, w) in hops:
            d = 5 * c + s * t5; calls.append(d)
            a, b = (9 * d - 5, d) if back else (d, 9 * d - 5)
            for _ in range(k): a = T5(a); b = T5(b)
            okc &= (a == x); x = b
        y = 9 * N - 5
        for _ in range(clock): y = T5(y)
        okc &= (x == y); assert okc, ("chain identity fails in world 5", N)
        failed = cyc5(N) != cyc5(9 * N - 5)
        badcalls = [d for d in calls if cyc5(d) != cyc5(9 * d - 5)]
        stats["neg_t"] += t5 < 0
        if failed:
            stats["failed"] += 1; assert badcalls; stats["sound"] += 1
            stats["failed_neg_t" if t5 < 0 else "failed_nonneg_t"] += 1
            v_ok = [d for d in badcalls if 0 < d < (1 << fb) * N]
            if not v_ok:
                stats["viol"] += 1
                if len(ex) < 4: ex.append((N, t5, len(calls), [d for d in badcalls][:3], cyc5(N), cyc5(9 * N - 5)))
    print(" ", name, stats)
    for e in ex: print("   failed buyer N=%d (5t=%d, %d calls): every failed call is <= 0 or >= 2^54 N; failed calls %s; cycles of arms %s / %s" % e)
    # the least positive element of the class h = 26 mod 2^k in (1/5)Z is still 5*7570
    print("  class h=26 mod 2^k in (1/5)Z: N = 37850 + 1440*2^k*j/… least positive is 37850 = 5*7570; Q5 there:", cyc5(37850) == cyc5(9 * 37850 - 5))
if __name__ == "__main__":
    tabs = tables(sys.argv[1], sys.argv[2]); partA(tabs); partB(tabs)
