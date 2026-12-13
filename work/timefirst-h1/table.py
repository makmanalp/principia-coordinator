"""Time-first rank test of the Row224HeightThreeDAG gate chains (exact integers, stdlib).
Rank K(x) = (o + lam*i, h, x): o, h = odd steps / steps to first 1 of the successful arm,
i = 0 if x succeeds, 1 if 9x-1 succeeds.  Variant K'(x) = (h + mu*i, o, x).
At a disagreement of D, only the first gate from the successful side is tied to D by identities."""
import json, sys
from fractions import Fraction
def T(n): return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1
def run(c0, c1, j):
    o = 0; x = c0
    for _ in range(j):
        if x & 1: o += 1
        x = T(x)
    assert c1 % (1 << j) == 0
    return x, c1 * 3**o >> j, o
def ends(f, k, bw):
    c0, c1 = f
    lo = (c0, c1); hi = (9 * c0 - 1, 9 * c1)
    a, b = (hi, lo) if bw else (lo, hi)
    ea = run(*a, k); eb = run(*b, k)
    return ea, eb  # (const, slope, odd) of entry, exit
def analyse(node):
    D0 = 244 + 576 * node['seed']; D1 = 576 * node['period']; J = node['clock']
    dlo = run(D0, D1, J); dhi = run(9 * D0 - 1, 9 * D1, J)
    cur = dlo[:2]; gates = []
    for e in node['edges']:
        en, ex = ends((e['c0'], e['c1']), e['k'], e['bw'])
        assert en[:2] == cur, 'connects fails'
        cur = ex[:2]
        gates.append((e, en, ex))
    assert cur == dhi[:2], 'end fails'
    return D0, D1, J, dlo, dhi, gates
def h1(e):
    if e['c0'] % 576 != 82: return None
    return 'whole' if e['c1'] % 576 == 0 else 'half'
def endtest(D0, D1, J, dside, e, harm, side):
    """side 'lo': D lower arm succeeds, helper arm harm is entry; 'hi': D upper succeeds, harm is exit."""
    i = 0 if side == 'lo' else 1
    if side == 'lo': ip = 1 if e['bw'] else 0
    else: ip = 0 if e['bw'] else 1
    do = harm[2] - dside[2]; dh = e['k'] - J
    contact_ok = harm[0] > 2
    smaller = (e['c0'] < D0 and e['c1'] <= D1)  # c < D for all u
    return dict(i=i, ip=ip, do=do, dh=dh, contact_ok=contact_ok, c_lt_D=smaller)
def lam_set(t, first='o'):
    """Set of real lam with K drop: returns (kind, bound) constraints."""
    d1 = t['do'] if first == 'o' else t['dh']
    d2 = t['dh'] if first == 'o' else t['do']
    tie_ok = d2 < 0 or (d2 == 0 and t['c_lt_D'])
    s = t['ip'] - t['i']
    if s == 0:
        ok = d1 < 0 or (d1 == 0 and tie_ok)
        return ('all' if ok else 'none', None)
    # need d1 + s*lam < 0 (or ==0 with tie)
    b = Fraction(-d1, s)  # boundary lam
    if s > 0: return ('lt' if not tie_ok else 'le', b)
    return ('gt' if not tie_ok else 'ge', b)
if __name__ == '__main__':
    nodes = json.load(open(sys.argv[1]))
    rows = []
    for P in 'ABCDEFG':
        for idx, n in enumerate(nodes[P]):
            D0, D1, J, dlo, dhi, gates = analyse(n)
            m = len(gates)
            hpos = [r + 1 for r, (e, _, _) in enumerate(gates) if h1(e) and e['ref'] is None]
            if not hpos: continue
            e1, en1, _ = gates[0]; em, _, exm = gates[-1]
            tlo = endtest(D0, D1, J, dlo, e1, en1, 'lo')
            thi = endtest(D0, D1, J, dhi, em, exm, 'hi')
            rows.append(dict(page=P, node=idx, D=(D0, D1), J=J, m=m, hpos=hpos,
                             g1=(e1['c0'], e1['c1'], e1['k'], e1['bw'], e1['ref']),
                             gm=(em['c0'], em['c1'], em['k'], em['bw'], em['ref']),
                             lo=tlo, hi=thi,
                             lo_o=lam_set(tlo, 'o'), hi_o=lam_set(thi, 'o'),
                             lo_h=lam_set(tlo, 'h'), hi_h=lam_set(thi, 'h')))
    json.dump(rows, open(sys.argv[2], 'w'), default=str)
    from collections import Counter
    print('nodes with primitive height-one edge:', len(rows))
    print('calls (primitive h1 edges):', sum(len(r['hpos']) for r in rows))
    print('m distribution:', sorted(Counter(r['m'] for r in rows).items()))
    end_calls = [(r, p) for r in rows for p in r['hpos'] if p == 1 or p == r['m']]
    print('h1 calls at an end gate:', len(end_calls), ' at g1:', sum(p == 1 for r, p in end_calls), ' at gm:', sum(p == r['m'] for r, p in end_calls))
    print('single-gate nodes with h1 edge:', sum(r['m'] == 1 for r in rows))
