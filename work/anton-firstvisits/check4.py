"""Claim (4) (PDF b946f391, 'Bounded differences of inverse clocks'): own checks.
(a) recompute the entropy certificate of p.4 (B=4096, K=96): per-depth costs and total < 13 nats;
(b) the deterministic record lemma of p.3: words sharing a block record agree at block ends (gaps
    4095/4096) and differ by <= 2K = 192 in between. Random geometric words; a second word with the
    same record is produced by random local moves accepted only if the full record is unchanged."""
import math, random, sys
from fractions import Fraction
B, K = 4096, 96

def F(n, k):  # Pr(Bin(n,1/2) <= k), exact
    if k < 0: return Fraction(0)
    k = min(k, n)
    s = 0; c = 1
    for i in range(k + 1):
        s += c; c = c * (n - i) // (i + 1)
    return Fraction(s, 2**n)

tot = 0.5 * math.log(18 * (2 * B + 1))
print("block-total cost (nats): %.6f  (PDF: 5.950704)" % tot)
costs = []
for j in range(0, 12):
    l = B / 2**j; h = l / 2
    hi = int(math.floor(h))  # half length at most h
    if hi < 1: break
    q = 4 * (F(2*hi + K, hi - 1) + F(2*hi - K - 1, hi - K - 1))
    q = float(q)
    q = max(q, 1e-12)  # PDF rounds q up to a multiple of 1e-12
    q = math.ceil(q * 1e12) / 1e12
    c = (B / l) * q * (1 + math.log(1 / q) + 0.5 * math.log(18 * (l + 1) / q))
    costs.append(math.ceil(c*1e6)/1e6)
print("per-depth (millionths):", [round(c * 1e6) for c in costs])
print("PDF:                     [3981460, 2450188, 542788, 24757, 173, 1, 1, 1, 1, 1, 1, 1]")
print("sum incl. total: %.6f nats  (< 13: %s)" % (tot + sum(costs), tot + sum(costs) < 13))

# ---- (b) record lemma ----
def record(w, lo, hi, out):
    """recursive record of w[lo:hi]; appends tuples; returns nothing"""
    l = hi - lo
    if l < 2: return
    m = lo + l // 2  # first half rounded down
    def dev_left(a, b):
        s = 0; mx = 0
        for j in range(a, b):
            s += w[j]; mx = max(mx, abs(s - 2 * (j - a + 1)))
        return mx
    def dev_right(a, b):
        s = 0; mx = 0
        for j in range(b - 1, a - 1, -1):
            s += w[j]; mx = max(mx, abs(s - 2 * (b - j)))
        return mx
    flag = dev_left(lo, m) > K or dev_right(m, hi) > K
    if flag:
        out.append((lo, hi, 1, sum(w[lo:m])))
        record(w, lo, m, out); record(w, m, hi, out)
    else:
        out.append((lo, hi, 0))

def rec(w):
    out = [("tot", sum(w))]; record(w, 0, len(w), out); return out

def geo(rng):
    a = 1
    while rng.random() < 0.5: a += 1
    return a

GREEDY = len(sys.argv) > 3
def maxdiff(w, v):
    cw = cv = md = 0
    for a, b in zip(w, v):
        cw += a; cv += b; md = max(md, abs(cw - cv))
    return md
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
worst = 0; trials = int(sys.argv[2]) if len(sys.argv) > 2 else 40; endok = True; nodes = []
for tr in range(trials):
    Lb = rng.choice((B - 1, B))
    w = [geo(rng) for _ in range(Lb)]
    r0 = rec(w); nodes.append(len(r0))
    v = list(w); acc = 0; cur = 0
    for mv in range(3000):  # move one unit of wait from position p to q nearby
        p = rng.randrange(Lb); q = min(Lb - 1, max(0, p + rng.randint(-200, 200)))
        if v[p] <= 1 or p == q: continue
        v[p] -= 1; v[q] += 1
        if rec(v) != r0 or (GREEDY and maxdiff(w, v) < cur): v[p] += 1; v[q] -= 1
        else:
            acc += 1
            if GREEDY: cur = maxdiff(w, v)
    cw = cv = 0; md = 0
    for j in range(Lb):
        cw += w[j]; cv += v[j]; md = max(md, abs(cw - cv))
    endok &= (cw == cv)
    worst = max(worst, md)
    print(f"trial {tr} len {Lb} record nodes {len(r0)} accepted moves {acc} max|diff| {md}")
print("block ends agree:", endok, " worst max|diff| =", worst, " (bound 192)", " PASS" if worst <= 2*K and endok else " FAIL")
