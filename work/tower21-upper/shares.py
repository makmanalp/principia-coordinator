#!/usr/bin/env python3
"""Dingus134: shares for the upper arm on cells h >= 77. Python stdlib.
 (1) exact:  D_h(L) = 2-adic share of w whose upper arm x_0 = 3^(h+2) w - 1 falls to B/K within L letters by the slope test
             27K*3^(h+2+j) <= 2^(h+4+t) (word count, Terras-style DP), and sigma_h(L) = share of words whose first L
             letters keep the arm >= n = 4B-1 (slope test 27*3^(h+2+j) >= 2^(h+6+t)): the ray-0 membership window.
 (2) from chain.py output: jump shares (Haar), S-rich jump shares, coverage of the survivors.
usage: shares.py exact | shares.py mc FILE [FILE..]
"""
import sys, json, math
K = 196609; LOG3 = math.log2(3)
LS = (50, 100, 200, 400, 800, 1600, 3200, 6400)
HS = (77, 100, 150, 200, 300, 400, 1000)
def g0(h): return math.log2(27) + (h + 2) * LOG3 - (h + 6)
def cup(h): return math.log2(27 * K) + (h + 2) * LOG3 - (h + 4)
def exact(h, Lmax, mode):
    """mode 'cash': absorbing when 27K*3^(E+j) <= 2^(h+4+t); mode 'die': absorbing when 27*3^(E+j) < 2^(h+6+t).
    returns list open[t] = number of words of length t never absorbed (as exact integers)."""
    E = h + 2
    cur = {0: 1}; out = [1]
    for t in range(1, Lmax + 1):
        nxt = {}
        for j, n in cur.items():
            for jj in (j, j + 1):
                if mode == 'cash': dead = 27 * K * 3 ** (E + jj) <= 2 ** (h + 4 + t)
                else: dead = 27 * 3 ** (E + jj) < 2 ** (h + 6 + t)
                if not dead: nxt[jj] = nxt.get(jj, 0) + n
        cur = nxt; out.append(sum(cur.values()))
    return out
def main_exact():
    Ls = (100, 200, 300, 400, 500, 600, 800, 1200, 1600)
    print("exact D_h(L): 2-adic share of the cell whose upper arm cashes by itself within L letters after the peak")
    print("   h  handicap | " + ' '.join('L=%-6d' % L for L in Ls))
    for h in HS:
        op = exact(h, Ls[-1], 'cash')
        print(" %4d  %6.2f  | " % (h, cup(h)) + ' '.join('%.5f ' % (1 - op[L] / 2 ** L) if L <= Ls[-1] else '' for L in Ls))
    print("exact sigma_h(L): share of words keeping the upper arm >= n for L letters (ray-0 window, size(w) ~ L+4)")
    print("   h  headstart | " + ' '.join('L=%-6d' % L for L in Ls))
    for h in HS:
        op = exact(h, Ls[-1], 'die')
        print(" %4d  %6.2f   | " % (h, g0(h)) + ' '.join('%.2e' % (op[L] / 2 ** L) for L in Ls))
    h = 77; op = exact(h, 4000, 'cash')
    print("decay exponent at h=77: -log2(open share)/L at L=1000,2000,4000: %.4f %.4f %.4f (limit 0.05004)" % tuple(
        -math.log2(op[L] / 2 ** L) / L for L in (1000, 2000, 4000)))
def main_mc(files):
    rows = []
    for fn in files:
        for line in open(fn): rows.append(json.loads(line))
    N = len(rows); print("samples: %d (+-%.3f)" % (N, 1 / N ** 0.5))
    def first(r, lev): return r["fp"][lev - 1] if lev - 1 < len(r["fp"]) else 10 ** 9
    tj = [min(r["abs"].values()) if r["abs"] else 10 ** 9 for r in rows]
    t21 = [r["abs"].get("21", 10 ** 9) for r in rows]
    print("Haar jump shares within L letters")
    print("            | " + ' '.join('L=%-6d' % L for L in LS))
    print(" delta=21   | " + ' '.join('%.4f  ' % (sum(t <= L for t in t21) / N) for L in LS))
    print(" (1-s)*sqrtL| " + ' '.join('%-8.1f' % ((1 - sum(t <= L for t in t21) / N) * L ** .5) for L in LS))
    print(" 21..32     | " + ' '.join('%.4f  ' % (sum(t <= L for t in tj) / N) for L in LS))
    for d in (22, 24, 28, 32):
        td = [r["abs"].get(str(d), 10 ** 9) for r in rows]
        print(" delta=%d   | " % d + ' '.join('%.4f  ' % (sum(t <= L for t in td) / N) for L in LS))
    mv = sum(r["mv"] for r in rows) / sum(min(t, LS[-1]) for t in t21)
    print("fraction of letters at which the delta=21 chain moves a level (c odd): %.4f" % mv)
    for h in HS:
        mn = int(math.floor(g0(h))) + 1; mc = int(math.ceil(cup(h)))
        tn = [first(r, mn) for r in rows]; tc = [first(r, mc) for r in rows]
        print("h=%d  head start %.1f bits, handicap %.1f bits" % (h, g0(h), cup(h)))
        print("  self-descent (MC)      | " + ' '.join('%.4f  ' % (sum(t <= L for t in tc) / N) for L in LS))
        print("  jump or self-descent   | " + ' '.join('%.4f  ' % (sum(min(a, b) <= L for a, b in zip(tj, tc)) / N) for L in LS))
        print("  S-rich jump (abs<death)| " + ' '.join('%.4f  ' % (sum(a <= L and a < b for a, b in zip(tj, tn)) / N) for L in LS))
        sv = [sum(b > L for b in tn) for L in LS]
        print("  survivors of L letters | " + ' '.join('%-8d' % s for s in sv))
        print("  covered among survivors| " + ' '.join(('%.4f  ' % (sum(a <= L and b > L for a, b in zip(tj, tn)) / s)) if s >= 50 else '   -    ' for L, s in zip(LS, sv)))
if __name__ == "__main__":
    if sys.argv[1] == "exact": main_exact()
    else: main_mc(sys.argv[2:])
