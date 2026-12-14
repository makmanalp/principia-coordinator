#!/usr/bin/env python3
"""Half-root positivity screens in control worlds (stdlib, exact integers; floats only for exp weights).

Map T(n) = n/2 (n even), (a*n + d)/2 (n odd).  World 3x+d: a = 3;  5x+1: a = 5, d = 1.
Our own reimplementation of the screens described in the thermal-window PROOF.md of
kolpakovalexander's baseline (read as a specification only; none of their code was run):
  uphill     : every state T^j(w), 1 <= j <= J, is >= R                       (their "T^j w >= floor")
  word bound : 2^j R <= u (a + c/R)^(o_j), o_j = odd steps among the first j  (c = max(d,0); c = 1 is the literal Collatz form)
  pred tests : an odd p < R with T^k(p) = some state T^j(w) ("predecessor-to-prefix": p < R would be rooted)
  weight     : 16 sigma_3(w) K(exp(-2 pi w/X)) / X^3,  K(q) = q - sum_{j>=1} (6*8^j+15) q^(2^j) / 7
Usage: kp.py worlds | shell | bins | big
"""
import sys, math
from fractions import Fraction

def T(n, a, d): return n // 2 if n % 2 == 0 else (a * n + d) // 2

def classify(a, d, N, cap=10**30, memo_max=None):
    """fate[n], 1 <= n <= N: the cycle reached, named by its element of least |value| ('esc' if |orbit| > cap)."""
    memo = {}; cyc = {}
    memo_max = memo_max or 64 * N
    for n0 in range(1, N + 1):
        n = n0; path = []; seen = {}
        while n not in memo and n not in seen and abs(n) <= cap:
            seen[n] = len(path); path.append(n); n = T(n, a, d)
        if n in memo: m = memo[n]
        elif abs(n) > cap: m = 'esc'
        else:
            loop = path[seen[n]:]; m = min(loop, key=abs)
            cyc[m] = (len(loop), sum(1 for x in loop if x % 2))
        for x in path:
            if abs(x) <= memo_max: memo[x] = m
    return memo, cyc

def orbit(w, a, d, cap=10**30):
    """states until the orbit closes: (pre-period + one period, index where the period starts) or cap."""
    seen = {}; st = []; n = w
    while n not in seen and abs(n) <= cap:
        seen[n] = len(st); st.append(n); n = T(n, a, d)
    return st, (seen[n] if n in seen else None)

def uphill(w, R, a, d):
    """largest J with T^j(w) >= R for 1 <= j <= J; 'forever' if the whole (eventually periodic) orbit is >= R."""
    st, per = orbit(w, a, d)
    for j, s in enumerate(st):
        if j and s < R: return j - 1
    return 'forever' if per is not None else '>=%d (orbit exceeds 1e30)' % (len(st) - 1)

def word_bound_fail(w, R, u, a, c, d, jmax):
    """first j <= jmax with 2^j R > u (a + c/R)^(o_j) along the true orbit of w, else None."""
    n = w; o = 0
    for j in range(1, jmax + 1):
        if n % 2: o += 1
        n = T(n, a, d)
        if (R << j) * R**o > u * (a * R + c)**o: return j
    return None

def pred_below(states, R, a, d, K):
    """least depth k <= K at which some state has an odd predecessor p with 0 < p < R (T^k p = state); exact backward tree."""
    best = None
    for j, s in enumerate(states):
        frontier = [s]
        for k in range(1, K + 1):
            if best and k >= best[0]: break
            nxt = []; rem = K - k
            for x in frontier:
                y = 2 * x
                if y <= (R + abs(d)) * a**rem: nxt.append(y)       # a node this large cannot come back below R
                t = 2 * x - d
                if t % a == 0:
                    p = t // a
                    if 0 < p < R: best = (k, j, s, p); nxt = []; break
                    if p > 0: nxt.append(p)
            frontier = nxt
            if not frontier: break
    return best

def sigma3(n):
    s = 0; i = 1
    while i * i <= n:
        if n % i == 0:
            s += i**3
            if i * i != n: s += (n // i)**3
        i += 1
    return s

def K(q):
    s = q; j = 1
    while True:
        t = (6 * 8**j + 15) / 7 * q**(2**j)
        if t < 1e-300: break
        s -= t; j += 1
    return s

def weight(w, X): return 16 * sigma3(w) * K(math.exp(-2 * math.pi * w / X)) / X**3

def deficit(missing, X):
    """sum of weights over the missing odd heads w (list), truncated at w <= 12 X (terms beyond are < 1e-28 each)."""
    return sum(weight(w, X) for w in missing if w <= 12 * X)

def xstar(missing, R, budget=0.01):
    """least X/R in (0.12, 1] at which the deficit over `missing` reaches the budget (each term increases with X <= R); bisection."""
    if deficit(missing, R) < budget: return None
    lo, hi = 0.12, 1.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if deficit(missing, mid * R) >= budget: hi = mid
        else: lo = mid
    return hi

def report_head(tag, w, R, a, d, K_depth=40):
    st, per = orbit(w, a, d)
    up = uphill(w, R, a, d)
    c = max(d, 0)
    span = 6 * len(st)
    lit = word_bound_fail(w, R, w, a, 1, d, span)
    own = word_bound_fail(w, R, w, a, c, d, span)
    pb = pred_below(st, R, a, d, K_depth)
    p1 = (2 * w - d) // a if (2 * w - d) % a == 0 else None
    wt = weight(w, R)
    print(f"  {tag}: head w={w}, R={R}, R/|d|={R/abs(d):.2f}; orbit {st[:14]}{'...' if len(st) > 14 else ''} (pre-period {per}, period {len(st)-per if per is not None else '?'})")
    print(f"     uphill (all states >= R): {up}; word bound with the world's own +d: {'holds for j<=%d' % span if own is None else 'FAILS at j=%d' % own};"
          f" with literal +1: {'holds for j<=%d' % span if lit is None else 'FAILS at j=%d' % lit}")
    print(f"     start-state predecessor (2w-d)/{a}: {p1}{' (< R)' if p1 is not None and 0 < p1 < R else ''};"
          f" any state, depth <= {K_depth}: {'no odd predecessor below R' if pb is None else 'p=%d reaches state %d (index %d) in %d steps' % (pb[3], pb[2], pb[1], pb[0])}")
    print(f"     weight at X=R: {wt:.6f}  ({wt/0.01:.2f} x the 0.01 budget); at X=0.12R: {weight(w, 0.12*R):.3e}")
    return up, pb, lit, own

WORLDS = [(3, 5, 20000), (3, -1, 20000), (3, 13, 20000), (3, 233, 40000), (3, -139, 40000), (5, 1, 3000)]

def worlds():
    for a, d, N in WORLDS:
        name = f"{a}x{d:+d}"
        memo, cyc = classify(a, d, N)
        fate = [None] + [memo[n] for n in range(1, N + 1)]
        root = fate[1]
        print(f"\n== {name}: all 1 <= n <= {N} classified; cycles found (least |element|: length, odd steps): "
              + ", ".join(f"{m}:({l},{q})" for m, (l, q) in sorted(cyc.items(), key=lambda t: abs(t[0]))[:12]) + (" ..." if len(cyc) > 12 else ""))
        print(f"  root convention: rooted = shares the fate of 1 (cycle of {root}). Fate of d={d}: {fate[abs(d)] if abs(d) <= N else '?'}")
        w0 = next(n for n in range(1, N + 1, 2) if fate[n] != root)
        missing = [n for n in range(1, N + 1, 2) if fate[n] != root]
        print(f"  FIRST missing odd head: {w0} (fate: cycle of {fate[w0]}); every n < {w0} is rooted")
        report_head("first head", w0, w0, a, d)
        if 12 * w0 <= N:
            print(f"     full deficit D(X) over all missing heads: X=R: {deficit(missing, w0):.6f}; X=0.121R: {deficit(missing, 0.121*w0):.3e}; X=0.5R: {deficit(missing, 0.5*w0):.3e};"
                  f" D reaches 0.01 at X = {xstar(missing, w0):.4f} R (one head alone: {xstar([w0], w0):.4f} R); missing odd heads in [R,2R): {sum(1 for x in missing if x < 2*w0)} of {sum(1 for x in range(w0, 2*w0) if x % 2)}")
        # per fate class: its least element is the first head for the invariant label [n not in class]
        cmin = {}
        for n in range(1, N + 1):
            cmin.setdefault(fate[n], n)
        rows = []
        for m in sorted(cyc, key=abs):
            if m <= 0 or m > N: continue
            l, q = cyc[m]
            rows.append((m, l, q, cmin[m]))
        same = [r for r in rows if r[0] == r[3]]
        print(f"  per-class view (label = 'not in this class'): {len(rows)} positive cycles; class minimum = cycle minimum for {len(same)}: {[r[0] for r in same][:20]}")
        print("  cycle_min  l  q  class_min  class_min/|d|  cycle_min/|d|")
        show = rows if len(rows) <= 10 else sorted(rows, key=lambda r: -r[3])[:6]
        for m, l, q, c in show: print(f"  {m:9d} {l:3d} {q:3d} {c:9d} {c/abs(d):10.2f} {m/abs(d):10.2f}")
        best = max(rows, key=lambda r: r[3])
        if best[3] != w0:
            c = best[3]
            report_head(f"largest class minimum (class of cycle {best[0]})", c, c, a, d)
        if a == 5:
            esc = [n for n in range(1, N + 1, 2) if fate[n] == 'esc']
            if esc:
                print(f"  starts exceeding 1e30 (not proved divergent): first {esc[:5]}, {len(esc)} of {N//2} odd n <= {N}")
                report_head("least such start", esc[0], esc[0], a, d)

def shell():
    """Replay of the half-root shell coefficients by direct E8 enumeration: a_n = sum_{v in E8, |v|^2 = 2n} (-1)^(v.alpha), alpha = e1-e2."""
    NMAX = 10
    tot = {}
    for par in (0, 1):                      # doubled coordinates c = 2v: all even or all odd, sum c = 0 mod 4, sum c^2 = 8n
        vals = [c for c in range(-9, 10) if c % 2 == par]
        dp = {}
        for c1 in vals:
            for c2 in vals:
                sg = -1 if ((c1 - c2) // 2) % 2 else 1
                key = (c1 * c1 + c2 * c2, (c1 + c2) % 4)
                if key[0] <= 8 * NMAX: dp[key] = dp.get(key, 0) + sg
        for _ in range(6):
            nd = {}
            for (s, r), v in dp.items():
                for c in vals:
                    s2 = s + c * c
                    if s2 <= 8 * NMAX:
                        k = (s2, (r + c) % 4); nd[k] = nd.get(k, 0) + v
            dp = nd
        for (s, r), v in dp.items():
            if r == 0 and s % 8 == 0: tot[s // 8] = tot.get(s // 8, 0) + v
    ok = True
    for n in range(1, NMAX + 1):
        w = n; j = 0
        while w % 2 == 0: w //= 2; j += 1
        pred = 16 * sigma3(w) if j == 0 else -16 * sigma3(w) * (6 * 8**j + 15) // 7
        ok &= (tot.get(n, 0) == pred)
        print(f"  n={n}: E8 signed shell count {tot.get(n, 0)}, formula {pred}")
    print("  shell identity for n <= %d: %s; a_0 = %d" % (NMAX, "MATCH" if ok else "MISMATCH", tot.get(0)))
    q = math.exp(-2 * math.pi)
    print(f"  K(e^-2pi)/e^-2pi = {K(q)/q:.6f}; 16 K(e^-2pi) = {16*K(q):.6f} (least weight of a head at X = R = w)")

def surviving_words(R, u, steps, a, c):
    """parity words (first step odd) of length `steps` allowed by 2^j R <= u (a + c/R)^(o_j) for all 1 <= j <= steps."""
    counts = [0, 1]
    for j in range(1, steps + 1):
        if j > 1: counts = [x + y for x, y in zip(counts + [0], [0] + counts)]
        for k in range(j + 1):
            if u * (a * R + c)**k < (R << j) * R**k: counts[k] = 0
    return sum(counts)

def bins():
    """Their small replay (heights 5..9, four bins, height-2 steps), in each world: word-count bound vs actual survivors."""
    for a, d in [(3, 1), (3, 5), (3, -1), (3, 13), (3, 233), (3, -139), (5, 1)]:
        tot_act = tot_own = tot_lit = 0; viol_own = viol_lit = None
        for h in range(5, 13):
            R = 1 << h; width = R // 4; steps = h - 2
            for idx in range(4, 8):
                u = (idx + 1) * width - 1
                act = 0
                for w in range(idx * width + 1, (idx + 1) * width, 2):
                    s = w
                    for _ in range(steps):
                        s = T(s, a, d)
                        if s < R: break
                    else: act += 1
                own = surviving_words(R, u, steps, a, max(d, 0)); lit = surviving_words(R, u, steps, a, 1)
                tot_act += act; tot_own += own; tot_lit += lit
                if act > own and viol_own is None: viol_own = (h, idx, act, own)
                if act > lit and viol_lit is None: viol_lit = (h, idx, act, lit)
        print(f"  {a}x{d:+d}: heights 5..12: actual survivors {tot_act}, bound with own +d {tot_own} (violation: {viol_own}), bound with literal +1 {tot_lit} (first violation (height, bin, actual, bound): {viol_lit})")

def big():
    """World 3x-7153 (7153 = 3^12 - 2^19): cycles of length 19 with 12 odd steps; which cycle minima are the least element of their class."""
    a, d = 3, -7153; N = int(sys.argv[2]) if len(sys.argv) > 2 else 1200000
    memo, cyc = classify(a, d, N, memo_max=8 * N)
    cmin = {}
    for n in range(1, N + 1): cmin.setdefault(memo[n], n)
    rows = [(m, cyc[m][0], cyc[m][1], cmin[m]) for m in sorted(cyc, key=abs) if 0 < m <= N]
    same = [r for r in rows if r[0] == r[3] and math.gcd(r[0], 7153) == 1]
    print(f"== 3x-7153, all n <= {N} classified: {len(rows)} positive cycles with minimum <= N; lengths {sorted(set(r[1] for r in rows))}")
    print(f"  fate of 1: {memo[1]}; cycles whose minimum is the least element of the whole class (unit classes): {len(same)}")
    for r in same[:3] + same[-3:]:
        print(f"  cycle_min {r[0]} (l={r[1]}, q={r[2]}), cycle_min/|d| = {r[0]/7153:.1f}")
    if same:
        m = same[-1][0]
        report_head("largest such head", m, m, a, d, K_depth=60)
        missing = [n for n in range(m, N + 1, 2) if memo[n] == m]
        print(f"     members of this class in [R, {N}]: {len(missing)}; deficit of the label 'not in this class' at X=R: >= {deficit(missing, m):.6f}; one head alone reaches 0.01 at X = {xstar([m], m):.4f} R")
        far = sorted(r[3] for r in rows if r[1] % 19 == 0 and math.gcd(r[0], 7153) == 1)
        print(f"  union label (missing = all unit classes of the (19k,12k) cycles found): first gap {far[0]} = {far[0]/7153:.1f} |d|")

def planted():
    """Planted return at a path record of 3x+1 (c = 1 at every state but one).  M = path record (orbit maximum above that of every
    smaller start), n* = the odd state whose 3x+1 image is the orbit maximum.  T' = T except T'(n*) = 2^k M <= (3n*+1)/2.
    Then every n < M has the same orbit under T' and T, and M is periodic under T': M is the first missing head of T'."""
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 1 << 22
    rec = 2; recs = []
    for n in range(3, N, 4):                       # n = 1 mod 4 drops below itself in two steps: never a record for n > 1
        x = n; mx = n
        while x >= n:
            x = T(x, 3, 1)
            if x > mx: mx = x
            if x == n: break
        if mx > rec: rec = mx; recs.append((n, mx))
    print(f"== planted return at path records of 3x+1 below {N}: {len(recs)} records (our own search; shortcut maxima)")
    print("  M  log2(M)  n*  clock J of n*  J/log2(M)  k  uphill(all states M..n* >= M)  word bound (literal +1) on the T'-cycle  first gap checked")
    for M, mx in recs:
        st = [M]
        while st[-1] != mx: st.append(T(st[-1], 3, 1))
        nstar = st[-2]; J = len(st) - 2
        assert nstar % 2 == 1 and (3 * nstar + 1) // 2 == mx
        k = 0
        while (M << (k + 1)) <= mx: k += 1
        cyc = st[:-1] + [M << i for i in range(k, 0, -1)]          # T'-cycle through M
        up = all(s >= M for s in cyc)
        # literal word bound along the planted cycle, three periods
        o = 0; ok = True; j = 0
        for rep in range(3):
            for s in cyc:
                j += 1
                if s % 2: o += 1
                if (M << j) * M**o > M * (3 * M + 1)**o: ok = False
        chk = '-'
        if M <= 120000:                                             # direct: every n < M reaches 1 under T' without meeting n*
            good = True
            for n in range(1, M):
                x = n
                while x != 1:
                    if x == nstar: good = False; break
                    x = T(x, 3, 1)
            chk = 'yes' if good else 'NO'
        print(f"  {M:9d} {math.log2(M):6.2f} {nstar:14d} {J:4d} {J/math.log2(M):6.2f} {k:3d}  {up}  {'holds' if ok else 'FAILS'}  {chk}")
    # heat of the planted label for small records: missing = starts whose T-orbit meets n*
    for M, mx in recs:
        if M > 5000: break
        st = [M]
        while st[-1] != mx: st.append(T(st[-1], 3, 1))
        nstar = st[-2]
        miss = []
        for n in range(M, 12 * M + 1, 2):
            x = n
            while x != 1 and x != nstar: x = T(x, 3, 1)
            if x == nstar: miss.append(n)
        print(f"  M={M}: missing odd heads in [M,12M]: {len(miss)} (first {miss[:6]}); D'(R) at X=R=M: {deficit(miss, M):.6f}; reaches 0.01 at X = {xstar(miss, M):.4f} R")

if __name__ == "__main__":
    {"worlds": worlds, "shell": shell, "bins": bins, "big": big, "planted": planted}[sys.argv[1]]()
