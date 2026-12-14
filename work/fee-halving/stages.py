#!/usr/bin/env python3
"""Read the four landed stage tables (PowerHalfTable, PowerLineChain: Quarter/Eighth/Sixteenth sheets)
as TEXT, rebuild every leaf's helper chain exactly as the Lean `decode`/`path` do, replay the chain
identity in exact integers, and tabulate the fee log2(d/v) of every call.  Stdlib only.
usage: stages.py HALF.lean LINECHAIN.lean OUTDIR"""
import sys, re, json, math
from fractions import Fraction as Fr
sys.setrecursionlimit(100000)

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def endpoint(c, s, j):
    """(T^j c, 3^odd * s/2^j): the Lean `endpoint`; needs 2^j | s."""
    assert s % (1 << j) == 0
    o = 0
    for _ in range(j):
        o += c & 1; c = T(c)
    return c, 3 ** o * (s >> j)
def upper(c, s): return 9 * c - 1, 9 * s

TOK = re.compile(r"\(|\)|\.split|\.done|limb\d+|\d+")
def parse(text, limbs):
    toks = TOK.findall(text); pos = 0
    def node():
        nonlocal pos
        t = toks[pos]
        if t == "(":
            pos += 1; r = node(); assert toks[pos] == ")"; pos += 1; return r
        if t == ".done":
            n, r = int(toks[pos + 1]), int(toks[pos + 2]); pos += 3; return ("done", n, r)
        if t == ".split":
            pos += 1; a = node(); b = node(); c = node(); return ("split", a, b, c)
        if t.startswith("limb"):
            pos += 1; return limbs[t]
        raise ValueError(t)
    return node()

def load(text):
    limbs = {}
    for m in re.finditer(r"def (limb\d+) : Tree :=\s*\n\s*(.*)\n", text):
        limbs[m.group(1)] = parse(m.group(2), {})
    m = re.search(r"def table : Tree :=\s*\n\s*(.*)\n", text)
    return parse(m.group(1), limbs)

def decode(fc, fs, r):
    k = (r // 2) % 128; w = (r // 256) % 128
    s = Fr(2) ** (k - 6) * 3 ** w if k < 6 else 2 ** (k - 6) * 3 ** w
    s = int(s)  # Lean nat subtraction: k-6 truncates at 0
    if k < 6: s = 3 ** w
    i = fc * s // fs + (r // 32768) % 2097152 - 1048576
    return (82 + 576 * i, 576 * s, r % 2 == 1, k, w)
def path(fc, fs, n, r):
    out = []
    for _ in range(n):
        out.append(decode(fc, fs, r)); r //= 68719476736
    return out

def leaves(tree, fc, fs, depth=0, addr=""):
    if tree[0] == "done":
        yield (fc, fs, depth, addr, path(fc, fs, tree[1], tree[2]))
    else:
        for i in range(3):
            yield from leaves(tree[1 + i], fc + fs * i, 3 * fs, depth + 1, addr + str(i))

def replay(fc, fs, clock, hops):
    """Chain.Valid, in exact integers, plus an independent numeric replay at t=0,1,2."""
    cur = endpoint(fc, fs, clock)
    for (c, s, back, k, w) in hops:
        assert c > 0 and s % (1 << k) == 0
        ent = endpoint(*(upper(c, s) if back else (c, s)), k)
        ext = endpoint(*((c, s) if back else upper(c, s)), k)
        if cur != ent: return False
        cur = ext
    if cur != endpoint(*upper(fc, fs), clock): return False
    for t in (0, 1, 2):          # numeric replay with plain T
        x = fc + fs * t
        for _ in range(clock): x = T(x)
        for (c, s, back, k, w) in hops:
            d = c + s * t; a, b = (9 * d - 1, d) if back else (d, 9 * d - 1)
            for _ in range(k): a = T(a); b = T(b)
            if a != x: return False
            x = b
        y = 9 * (fc + fs * t) - 1
        for _ in range(clock): y = T(y)
        if x != y: return False
    return True

STAGES = [  # name, namespace, clock, modulus, initial, target, factor bits
    ("half 0->2 mod 4", None, 7, 1152, 82, 658, 54),
    ("quarter 6->2 mod 8", "PowerQuarterTable", 8, 2304, 1810, 658, 68),
    ("eighth 2->10 mod 16", "PowerEighthTable", 9, 4608, 658, 2962, 87),
    ("sixteenth 10->26 mod 32", "PowerSixteenthTable", 10, 9216, 2962, 7570, 84),
]
def main(half, chain, outdir):
    htxt = open(half).read(); ctxt = open(chain).read()
    summary = []
    for si, (name, ns, clock, M, init, target, fb) in enumerate(STAGES):
        if ns is None: text = htxt
        else:
            a = ctxt.index("namespace CollatzConjecture." + ns); b = ctxt.index("end CollatzConjecture." + ns)
            text = ctxt[a:b]
        tree = load(text)
        rows = []; nleaf = 0; ncall = 0; bad = 0
        hist = {}; below_leaves = 0; maxlog = -1e9; maxleaf = None; minmaxlog = 1e9; minmaxleaf = None
        ncall_below = 0; kraft = Fr(0)
        for (fc, fs, depth, addr, hops) in leaves(tree, init, M):
            nleaf += 1; kraft += Fr(1, 3 ** depth)
            if not replay(fc, fs, clock, hops): bad += 1
            leafmax = -1e9; allbelow = True
            for hi, (c, s, back, k, w) in enumerate(hops):
                ncall += 1
                assert c % M == target and s % M == 0, (name, addr)
                assert c < (1 << fb) * fc and s <= (1 << fb) * fs
                rho = Fr(s, fs); r0 = Fr(c, fc)          # d/v at t->inf and at t=0
                sup = max(rho, r0); lg = math.log2(sup)
                # exponents: rho = 2^(k-clock) * 3^(w-depth)
                assert rho == Fr(2) ** (k - clock) * Fr(3) ** (w - depth)
                below = (c < fc and s <= fs)
                ncall_below += below; allbelow &= below
                b = math.floor(lg / 4) * 4
                hist[b] = hist.get(b, 0) + 1
                leafmax = max(leafmax, lg)
                rows.append((addr, depth, fc, hi, int(back), k, w, c, round(math.log2(rho), 3), round(math.log2(r0), 3)))
            below_leaves += allbelow
            if leafmax > maxlog: maxlog, maxleaf = leafmax, (addr, depth, fc, len(hops))
            if leafmax < minmaxlog: minmaxlog, minmaxleaf = leafmax, (addr, depth, fc, len(hops))
        with open(f"{outdir}/calls_stage{si+1}.tsv", "w") as f:
            f.write("leaf\tdepth\tleaf_const\thop\tbackwards\tclock\tw\thelper_const\tlog2_slope_ratio\tlog2_const_ratio\n")
            for r in rows: f.write("\t".join(map(str, r)) + "\n")
        lgs = sorted(max(r[8], r[9]) for r in rows)
        q = lambda p: lgs[min(len(lgs) - 1, int(p * len(lgs)))]
        s = dict(stage=name, clock=clock, modulus=M, initial=init, target=target, factor_bits=fb,
                 leaves=nleaf, calls=ncall, kraft=str(kraft), replay_bad=bad,
                 calls_below_buyer=ncall_below, leaves_all_below=below_leaves,
                 log2_fee_min=lgs[0], q10=q(.1), median=q(.5), q90=q(.9), max=lgs[-1],
                 calls_fee_lt_1bit=sum(1 for x in lgs if x < 1), calls_fee_lt_0=sum(1 for x in lgs if x < 0),
                 max_leaf=maxleaf, best_leaf=(minmaxleaf, round(minmaxlog, 3)),
                 hist4=dict(sorted(hist.items())))
        summary.append(s); print(json.dumps(s))
    json.dump(summary, open(f"{outdir}/summary.json", "w"), indent=1)
if __name__ == "__main__": main(*sys.argv[1:4])
