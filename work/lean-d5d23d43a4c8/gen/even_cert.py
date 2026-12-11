#!/usr/bin/env python3
# even_cert.py -- decode the landed one-family certificate, list the rows that call a comparison at an odd
# parent index, and check an even-index replacement certificate.
#   python3 even_cert.py decode OneFamilyReductionCore.lean OneFamilyReduction.lean   -> keep.tsv, need.txt
#   ./gen_even 288 < need.txt > new.tsv
#   python3 even_cert.py verify keep.tsv need.txt new.tsv                             -> checks, even_rows.tsv
import re, sys, hashlib, random
from fractions import Fraction
K = 196609
def decode(core_path, red_path):
    core = open(core_path, encoding='utf-8').read(); red = open(red_path, encoding='utf-8').read()
    g = int(re.search(r'def grammar : ℕ := (0x[0-9a-f]+)', core).group(1), 16)
    hexes = lambda s: [int(x, 16) for x in re.findall(r'0x[0-9a-f]+', s)]
    ts = hexes(re.search(r'def treeStream : List ℕ := \[(.*?)\]', core, re.S).group(1))
    ws = hexes(re.search(r'def wordStream : List ℕ := \[(.*?)\]', red, re.S).group(1))
    LET = {1: 'H', 2: 'D', 3: 'O', 4: 'I', 5: 'G', 6: 'R', 7: 'A', 8: 'J'}; memo = {}
    def expand(sym):                                   # grammar rule i-9: children l, r (10 bits each)
        if sym < 9: return LET[sym]
        if sym not in memo:
            v = g >> (65*(sym-9)); memo[sym] = expand(v % 1024) + expand((v//1024) % 1024)
        return memo[sym]
    def word_at(off):                                  # symbols of 10 bits, ended by 0
        w = (ws[off//2048] >> (10*(off % 2048))) % (1 << 280); out = ''
        while w % 1024: out += expand(w % 1024); w //= 1024
        return out
    rows = []
    def tree(st, r, h):                                # OneFamilyReductionCore.tree
        t = st % 4
        if t == 2: return tree(tree(st//4, r, 2*h), r+h, 2*h)
        if t == 3: return tree(tree(tree(st//4, r, 3*h), r+h, 3*h), r+2*h, 3*h)
        if t == 1:
            addr = (st//4) % 262144; tree(ts[addr//8192] >> (addr % 8192), r, h); return st//1048576
        rows.append((r, h, word_at((st//4) % 32768))); return st//131072
    for addr, r, h in [(49062,0,2),(81758,1,4),(89992,3,24),(138258,15,24),(178724,7,12),(16365,11,12)]:   # root_row
        tree(1+4*addr, r, h)
    return rows
def run(r, h, w, even):
    """Replay w on n = 4(r+hj)+3.  even=True: comparisons only at parents 10+288k.  Returns (a', s', gates) or None."""
    a, s = 4*r+3, 4*h; M = 288 if even else 144; gates = []
    for L in w:
        if L == 'H':
            if a % 2 or s % 2: return None
            a, s = a//2, s//2
        elif L == 'D': a, s = 2*a, 2*s
        elif L == 'O':
            if a % 2 != 1 or s % 2: return None
            a, s = 3*(a//2)+2, 3*(s//2)
        elif L == 'I':
            if a % 3 != 2 or s % 3: return None
            a, s = 2*(a//3)+1, 2*(s//3)
        elif L == 'G':
            if a % M != 10 or s % M: return None
            gates.append((a, s)); a, s = 9*a-1, 9*s
        elif L == 'R':
            if a % (9*M) != 89 or s % (9*M): return None
            a, s = (a+1)//9, s//9; gates.append((a, s))
        elif L == 'A':
            if a % 2 != 1 or s % 2: return None
            a, s = 8*(a//2)+5, 4*s
        elif L == 'J':
            if a % 8 != 5 or s % 8: return None
            a, s = 2*(a//8)+1, s//4
        else: return None
    if not (0 < a < 4*r+3 and s <= 4*h): return None
    if any(not (c < K*(4*r+3) and e <= K*4*h) for c, e in gates): return None
    return a, s, gates
def read_rows(path):
    out = []
    for line in open(path):
        p = line.split()
        if len(p) == 3 and p[0] != 'OPEN': out.append((int(p[0]), int(p[1]), p[2]))
    return out
def main():
    if sys.argv[1] == 'decode':
        rows = decode(sys.argv[2], sys.argv[3])
        assert all(run(r, h, w, False) is not None for r, h, w in rows)
        keep = [x for x in rows if run(*x, True) is not None]; need = [x for x in rows if run(*x, True) is None]
        uses = [(c, e) for x in rows for (c, e) in run(*x, False)[2]]
        par = lambda c, e: 'mixed' if (e//144) % 2 else ('even' if ((c-10)//144) % 2 == 0 else 'odd')
        cnt = {t: sum(1 for c, e in uses if par(c, e) == t) for t in ('even', 'odd', 'mixed')}
        print('rows', len(rows), 'distinct words', len(set(w for _, _, w in rows)), 'gate uses', len(uses), cnt)
        print('rows passing with even index only:', len(keep), ' rows to replace:', len(need),
              ' density', float(sum(Fraction(1, h) for _, h, _ in need)))
        open('keep.tsv', 'w').write(''.join('%d\t%d\t%s\n' % x for x in keep))
        open('need.txt', 'w').write(''.join('%d %d\n' % (r, h) for r, h, _ in need))
    else:
        keep = read_rows(sys.argv[2]); need = [tuple(map(int, l.split())) for l in open(sys.argv[3])]
        new = read_rows(sys.argv[4]); by = {(r, h): w for r, h, w in new}
        assert not any(l.startswith('OPEN') for l in open(sys.argv[4])), 'the search left open classes'
        bad = [x for x in keep + new if run(*x, True) is None]
        print('rows', len(keep) + len(new), '(kept %d, new %d)' % (len(keep), len(new)), ' failing rows:', len(bad))
        used = set()
        def tiles(r, h, d=0):                          # splitTwo / splitThree
            if (r, h) in by: used.add((r, h)); return True
            return d < 14 and any(all(tiles(r+h*i, h*p, d+1) for i in range(p)) for p in (2, 3))
        print('replaced classes not tiled:', sum(1 for r, h in need if not tiles(r, h)), ' unused new rows:', len(new) - len(used))
        allrows = sorted(keep + new, key=lambda x: (x[1], x[0]))
        print('total density:', sum(Fraction(1, h) for _, h, _ in allrows))
        txt = ''.join('%d\t%d\t%s\n' % x for x in allrows); open('even_rows.tsv', 'w').write(txt)
        print('letters', sum(len(w) for _, _, w in allrows), ' gate uses', sum(len(run(*x, True)[2]) for x in allrows),
              ' max h', max(h for _, h, _ in allrows), ' sha256', hashlib.sha256(txt.encode()).hexdigest())
        table = {}
        for r, h, w in allrows: table.setdefault(h, {})[r] = w
        def step(k):                                   # numeric replay on one integer n = 4k+3
            for h in table:
                w = table[h].get(k % h)
                if w is not None: break
            n = m = 4*k+3
            for L in w:
                if L == 'H': assert m % 2 == 0; m //= 2
                elif L == 'D': m *= 2
                elif L == 'O': assert m % 2 == 1; m = (3*m+1)//2
                elif L == 'I': assert m % 3 == 2; m = (2*m-1)//3
                elif L == 'G': assert m % 288 == 10 and m < K*n; m = 9*m-1
                elif L == 'R': assert m % 2592 == 89; m = (m+1)//9; assert m < K*n
                elif L == 'A': assert m % 2 == 1; m = 4*m+1
                elif L == 'J': assert m % 8 == 5; m = (m-1)//4
            assert 0 < m < n
        random.seed(1)
        for k in range(300000): step(k)
        for _ in range(200000): step(random.getrandbits(random.choice([8, 16, 32, 64, 128, 256])))
        print('numeric replay: all n = 4k+3 with k < 300000 and 200000 random n up to 258 bits reach a smaller positive integer')
main()
