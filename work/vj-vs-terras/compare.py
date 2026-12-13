#!/usr/bin/env python3
"""V J open set (census n-80d9ed8bb8, work/addrcensus/res) vs classical non-stopping sets, class by class.
Exact integers only, stdlib.

Row (2,k): B = A0 + S0*r, S0 = 576*2^k = 9*2^(6+k).  A class of depth d is r mod 2^d, i.e. B mod 9*2^(6+k+d);
it fixes the first L = 6+k+d parity bits of the shortcut map T (odd: (3x+1)/2, even: x/2) for B and for 9B-1.
o_i = number of odd steps among the first i steps.

Sets compared at depth d (all prefix-closed, i.e. unions of cylinders):
  KB   : Terras coefficient non-stopping for B      : 3^o_i > 2^i for all 1 <= i <= L   (empty: B is even)
  KU   : Terras coefficient non-stopping for 9B-1   : 3^o_i > 2^i for all 1 <= i <= L
  DB   : census formal non-drop, lower arm B        : 324 * 3^o_i > 2^i  for all i <= L
  DU   : census formal non-drop, upper arm 9B-1     : 2916 * 3^o_i > 2^i for all i <= L
  DI   : interval-only open = DB or DU  (the class is closed by the interval rule only if both arms dropped)
  DBU  : DB and DU
  O0   : census open, grammar G0 (merged / helper path / fork), = R_d of n-80d9ed8bb8
  O1   : census open, grammar G1 (G0 plus interval flag)  [only depth >= 12, where open.tsv has the g1 flag]
Usage: python3 -I compare.py [ADDRCENSUS_RES_DIR] > table.tsv   (witnesses, settled-flag check to stderr files)
"""
import sys, gzip, os
RES = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'addrcensus', 'res')
OUT = os.path.dirname(os.path.abspath(__file__))
RHO = 10224495779
ROWS = {k: (82 + 576 * ((RHO + 2**(k-1)) % 2**k), 576 * 2**k) for k in (1, 2, 3, 4)}
EXACT = {1: 17, 2: 15, 3: 15, 4: 14}

def word(x, L):
    w = []
    for _ in range(L):
        if x & 1: w.append(1); x = (3*x + 1) >> 1
        else: w.append(0); x >>= 1
    return w

def nondrop(w, R):
    """R * 3^o_i > 2^i for all 1 <= i <= len(w)"""
    o = 0; p3 = R; p2 = 1
    for b in w:
        if b: o += 1; p3 *= 3
        p2 *= 2
        if p3 <= p2: return False
    return True

def first_drop(w, R):
    o = 0; p3 = R; p2 = 1
    for i, b in enumerate(w, 1):
        if b: p3 *= 3
        p2 *= 2
        if p3 <= p2: return i
    return None

def load(k):
    tag = 'r2%d' % k
    closed = {}          # depth -> set of residues closed (paid/merged/fork) at that depth
    for l in gzip.open(os.path.join(RES, tag + '.paid.tsv.gz'), 'rt'):
        if l.startswith('#'): continue
        p = l.split('\t'); closed.setdefault(int(p[1]), set()).add(int(p[2]))
    opn = {}             # depth -> {residue: (flags, g1closed)}
    for l in gzip.open(os.path.join(RES, tag + '.open.tsv.gz'), 'rt'):
        if l.startswith('#'): continue
        p = l.rstrip('\n').split('\t'); opn.setdefault(int(p[1]), {})[int(p[2])] = (int(p[4]), int(p[5]))
    return closed, opn

def sets_at(k, d, rs):
    A0, S0 = ROWS[k]; L = 6 + k + d
    out = {}
    for r in rs:
        B = A0 + S0 * r; wb = word(B, L); wu = word(9*B - 1, L)
        out[r] = (nondrop(wb, 1), nondrop(wu, 1), nondrop(wb, 324), nondrop(wu, 2916), wb, wu)
    return out

def stats(X, Y):
    i = len(X & Y); u = len(X | Y)
    return len(X), len(Y), i, (i / u if u else 1.0), len(X - Y), len(Y - X)

def minimal(S, d, parentS):
    """cylinders of S at depth d whose parent class is not in S (new cylinders born at depth d)"""
    if d == 0: return len(S)
    return sum(1 for r in S if (r % (1 << (d-1))) not in parentS)

def main():
    tab = open(os.path.join(OUT, 'table.tsv'), 'w')
    wit = open(os.path.join(OUT, 'witnesses.tsv'), 'w')
    flg = open(os.path.join(OUT, 'settled_vs_drop.tsv'), 'w')
    smp = open(os.path.join(OUT, 'sampled.tsv'), 'w')
    tab.write('# row\tdepth\tL\tA\tB_set\t|A|\t|B|\t|A&B|\tJaccard\t|A-B|\t|B-A|\tnew_cyl(A-B)\tnew_cyl(B-A)\n')
    wit.write('# row\tdepth\tresidue\tB\twhich\tstatus\tKU\tDB\tDU\tfirstdrop_B(324)\tfirstdrop_U(2916)\tword_B\tword_9B-1\n')
    flg.write('# row\tdepth\tn_open\tlower_settled\tlower_settled&DB(not dropped)\tlower_dropped(!DB)&!settled\tupper_settled\tupper_settled&DU\tupper_dropped&!settled\n')
    smp.write('# row\tdepth\tsample\topen_G0\tDI\tDU\tKU\tO0&DI\tO0-DI\tDI-O0\tO0&KU\tKU-O0\n')
    for k in (1, 2, 3, 4):
        A0, S0 = ROWS[k]; row = '(2,%d)' % k
        closed, opn = load(k)
        prevO = {0: None}; prev = {}
        O0 = {0}  # depth-0 universe residue 0
        for d in range(0, EXACT[k] + 1):
            univ = range(1 << d)
            if d >= 12:
                O0 = set(opn[d].keys())
                chk = {r for r in univ if (r % (1 << (d-1))) in prev['O0']} - closed.get(d, set())
                assert chk == O0, ('open.tsv vs paid.tsv tree mismatch', k, d)
                O1 = {r for r, (f, g) in opn[d].items() if g == 0}
            else:
                if d > 0:
                    O0 = {r for r in univ if (r % (1 << (d-1))) in prev['O0']}
                O0 = O0 - closed.get(d, set())
                O1 = None
            info = sets_at(k, d, univ)
            KB = {r for r, v in info.items() if v[0]}; KU = {r for r, v in info.items() if v[1]}
            DB = {r for r, v in info.items() if v[2]}; DU = {r for r, v in info.items() if v[3]}
            DI = DB | DU; DBU = DB & DU
            cur = dict(O0=O0, O1=O1, KB=KB, KU=KU, DB=DB, DU=DU, DI=DI, DBU=DBU)
            pairs = [('O0', 'DI'), ('O0', 'DU'), ('O0', 'DB'), ('O0', 'DBU'), ('O0', 'KU'), ('O0', 'KB')]
            if O1 is not None: pairs += [('O1', 'DI'), ('O1', 'DU'), ('O1', 'KU')]
            for a, b in pairs:
                X, Y = cur[a], cur[b]; s = stats(X, Y)
                if d > 0 and prev.get(a) is not None and prev.get(b) is not None:
                    pa = prev[a] - prev[b]; pb = prev[b] - prev[a]
                    na = minimal(X - Y, d, pa); nb = minimal(Y - X, d, pb)
                else: na = nb = ''
                tab.write('%s\t%d\t%d\t%s\t%s\t%d\t%d\t%d\t%.6f\t%d\t%d\t%s\t%s\n' % ((row, d, 6+k+d, a, b) + s + (na, nb)))
            # witnesses at depths 12 and deepest exact
            if d in (12, EXACT[k]):
                st = lambda r: ('open' if r in O0 else 'closed')
                groups = [('O0-DI', sorted(O0 - DI)[:4]), ('DI-O0', sorted(DI - O0)[:4]), ('O0-KU', sorted(O0 - KU)[:2]),
                          ('KU-O0', sorted(KU - O0)[:4])]
                if O1 is not None: groups += [('O1-DI', sorted(O1 - DI)[:4]), ('DI&O0-O1', sorted((DI & O0) - O1)[:4])]
                for name, lst in groups:
                    for r in lst:
                        v = info[r]; B = A0 + S0 * r
                        wit.write('%s\t%d\t%d\t%d\t%s\t%s\t%d\t%d\t%d\t%s\t%s\t%s\t%s\n' % (row, d, r, B, name, st(r), v[1], v[2], v[3],
                                  first_drop(v[4], 324), first_drop(v[5], 2916), ''.join(map(str, v[4])), ''.join(map(str, v[5]))))
            if d >= 12:
                ls = lsDB = ldns = us = usDU = udns = 0
                for r, (f, g) in opn[d].items():
                    v = info[r]
                    if f & 1:
                        ls += 1; lsDB += v[2]
                    elif not v[2]: ldns += 1
                    if f & 2:
                        us += 1; usDU += v[3]
                    elif not v[3]: udns += 1
                flg.write('%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n' % (row, d, len(opn[d]), ls, lsDB, ldns, us, usDU, udns))
            prev = cur
        # sampled levels (fixed-seed uniform subsample of 400 classes per level in the census)
        for d in sorted(x for x in opn if x > EXACT[k]):
            samp = set(opn[d]) | closed.get(d, set()); o = set(opn[d])
            info = sets_at(k, d, samp)
            DI = {r for r in samp if info[r][2] or info[r][3]}; DU = {r for r in samp if info[r][3]}; KU = {r for r in samp if info[r][1]}
            smp.write('%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n' % (row, d, len(samp), len(o), len(DI), len(DU), len(KU),
                      len(o & DI), len(o - DI), len(DI - o), len(o & KU), len(KU - o)))
    for f in (tab, wit, flg, smp): f.close()

if __name__ == '__main__':
    main()
