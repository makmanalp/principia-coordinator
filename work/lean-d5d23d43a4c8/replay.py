#!/usr/bin/env python3
# Independent replay of the even-index one-family certificate (n-7ddf2dd9b7).  Sbrisolona, 2026-12-09.
#   python3 -I replay.py <OneFamilyReductionCore.lean> <OneFamilyReduction.lean> <new.tsv> <outdir>
# 1. decode the landed certificate straight from the Lean literals (tree / leafOK / word as in the Core file);
# 2. kept rows = landed rows whose word passes the even replay; union with new.tsv; SHA of sorted list;
# 3. replay every row with the Lean letter laws, G/R read at modulus 288 (parent 10+288k);
# 4. coverage: r < h, pairwise disjoint classes, sum 1/h = 1  (=> exact partition of k >= 0).
import re, sys, hashlib
from fractions import Fraction
from math import gcd

K = 196609
def laws(M):  # letter -> (m, d, M, D, p, q): x = m k + d -> M' k + D, parent bound q + p k
    return {'H': (2, 0, 1, 0, 0, 0), 'D': (1, 0, 2, 0, 0, 0), 'O': (2, 1, 3, 2, 0, 0), 'I': (3, 2, 2, 1, 0, 0),
            'G': (M, 10, 9 * M, 89, M, 10), 'R': (9 * M, 89, M, 10, M, 10),
            'A': (2, 1, 8, 5, 0, 0), 'J': (8, 5, 2, 1, 0, 0)}
LAW144, LAW288 = laws(144), laws(288)

def replay(r, h, w, L):
    a, s, A, B, gates = 4 * r + 3, 4 * h, 0, 0, 0
    for c in w:
        m, d, M, D, p, q = L[c]
        if a % m != d or s % m != 0:
            return None
        if p:
            gates += 1
            pa, pe = q + p * (a // m), p * (s // m)
            # parent form must really be 10 (mod 288) along the whole ray when L is LAW288
            if L is LAW288 and (pa % 288 != 10 or pe % 288 != 0):
                return None
            A, B = max(A, pa), max(B, pe)
        a, s = M * (a // m) + D, M * (s // m)
    if not (0 < a < 4 * r + 3 and s <= 4 * h and A < K * (4 * r + 3) and B <= K * 4 * h):
        return None
    return (a, s, A, B, gates)

def decode(core, red):
    g = int(re.search(r'def grammar : ℕ := (0x[0-9a-f]+)', core).group(1), 16)
    hx = lambda t: [int(x, 16) for x in re.findall(r'0x[0-9a-f]+', t)]
    ts = hx(re.search(r'def treeStream : List ℕ := \[(.*?)\]', core, re.S).group(1))
    ws = hx(re.search(r'def wordStream : List ℕ := \[(.*?)\]', red, re.S).group(1))
    roots = [tuple(int(v) for v in t) for t in re.findall(r'\((\d+), (\d+), (\d+)\)', ''.join(re.findall(r'theorem ok\d : acceptL[^\n]*', red)))]
    nth = lambda l, i: l[i] if i < len(l) else 0
    LET = ' HDOIGRAJ'
    memo = {}
    def ex(i):
        if i < 9:
            return LET[i] if i else ''
        if i not in memo:
            v = g >> (65 * (i - 9)); memo[i] = ex(v % 1024) + ex(v // 1024 % 1024)
        return memo[i]
    def word(off):
        w = (nth(ws, off // 2048) >> (10 * (off % 2048))) % 2 ** 280; o = ''
        while w % 1024:
            o += ex(w % 1024); w //= 1024
        return o
    rows = []
    def tree(st, r, h):
        t = st % 4
        if t == 2:
            return tree(tree(st // 4, r, 2 * h), r + h, 2 * h)
        if t == 3:
            return tree(tree(tree(st // 4, r, 3 * h), r + h, 3 * h), r + 2 * h, 3 * h)
        if t == 1:
            ad = st // 4 % 262144; tree(nth(ts, ad // 8192) >> (ad % 8192), r, h); return st // 1048576
        rows.append((r, h, word(st // 4 % 32768))); return st // 131072
    for ad, r, h in roots:
        tree(1 + 4 * ad, r, h)
    return roots, rows

def main():
    core, red = open(sys.argv[1]).read(), open(sys.argv[2]).read()
    roots, landed = decode(core, red)
    print('roots', roots, 'landed rows', len(landed))
    bad144 = [x for x in landed if replay(*x, LAW144) is None]
    print('landed rows failing the 144 replay:', len(bad144))
    keep = [x for x in landed if replay(*x, LAW288) is not None]
    print('landed rows passing the even replay (kept):', len(keep), 'replaced:', len(landed) - len(keep))
    new = []
    for ln in open(sys.argv[3]):
        r, h, w = ln.rstrip('\n').split('\t'); new.append((int(r), int(h), w))
    rows = keep + new
    rows.sort(key=lambda x: (x[1], x[0]))
    txt = ''.join('%d\t%d\t%s\n' % x for x in rows).encode()
    open(sys.argv[4] + '/even_rows_mine.tsv', 'wb').write(txt)
    print('total rows', len(rows), 'sha', hashlib.sha256(txt).hexdigest(), 'bytes', len(txt))
    fails, gates, letters, maxh = [], 0, 0, 0
    for x in rows:
        v = replay(*x, LAW288)
        if v is None:
            fails.append(x)
        else:
            gates += v[4]
        letters += len(x[2]); maxh = max(maxh, x[1])
    print('replay failures:', len(fails), fails[:3])
    print('gate uses', gates, 'letters', letters, 'max h', maxh)
    # coverage
    assert all(0 <= r < h for r, h, _ in rows), 'r >= h somewhere'
    assert all(set(w) <= set('HDOIGRAJ') for _, _, w in rows)
    tot = sum(Fraction(1, h) for _, h, _ in rows)
    print('sum 1/h =', tot)
    rs = [x[0] for x in rows]; hs = [x[1] for x in rows]
    try:
        import numpy as np
        R, Hh = np.array(rs, dtype=np.int64), np.array(hs, dtype=np.int64)
        clash = 0
        for i in range(len(rows)):
            gg = np.gcd(Hh[i], Hh[i + 1:])
            clash += int(np.count_nonzero((R[i] - R[i + 1:]) % gg == 0))
    except ImportError:
        clash = sum(1 for i in range(len(rows)) for j in range(i + 1, len(rows)) if (rs[i] - rs[j]) % gcd(hs[i], hs[j]) == 0)
    print('overlapping pairs:', clash)
    print('PASS' if not fails and tot == 1 and clash == 0 else 'FAIL')

main()
