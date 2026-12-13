"""Part B (verification): concrete-integer check of every row in rows310.json, partition
check mod 2^EMAX, clock-drop check on actual first-hit times, negative controls.
Usage: python3 -I verify_rows.py [NCONSEC] [NRAND] [seed]"""
import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import Tk, first_hit

here = os.path.dirname(os.path.abspath(__file__))
NC = int(sys.argv[1]) if len(sys.argv) > 1 else 200
NR = int(sys.argv[2]) if len(sys.argv) > 2 else 40
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 44)
D = json.load(open(os.path.join(here, 'rows310.json')))
EMAX, rows, residual = D['EMAX'], D['rows'], D['residual']
M = 2 ** EMAX


def check(R, t, clocks=False):
    e, r = R['e'], R['r']
    x = r + 2 ** e * t
    u, v = Tk(x, e), Tk(9 * x + 2, e)
    if R['kind'] == 'eq':
        if u != v: return False
        return True
    Yc, Ys = R['Y']; j = R['j']
    y = Yc + Ys * t
    if y < 1: return False
    A, B = (u, v) if R['orient'] == 'xy' else (v, u)
    if not (Tk(y, j) == A and Tk(9 * y + 2, j) == B): return False
    if min(A, B) <= 2:
        if t not in R['small']: return False
        first_hit(x); first_hit(9 * x + 2)
    elif clocks:
        a, b = (y, 9 * y + 2) if R['orient'] == 'xy' else (9 * y + 2, y)
        d = e - j
        if first_hit(x) - first_hit(a) != d or first_hit(9 * x + 2) - first_hit(b) != d:
            return False
    return True


ts = list(range(NC)) + [rng.getrandbits(200) for _ in range(NR)]
nchecks = 0
for R in rows:
    for i, t in enumerate(ts):
        assert check(R, t, clocks=(i < 60)), (R, t)
        nchecks += 1
# also: no contact <= 2 beyond the listed small t (contacts are increasing in t)
print('rows', len(rows), 'concrete checks', nchecks, '(per row: %d consecutive t, %d random 200-bit t;'
      ' first-hit clock drops checked on t<60)' % (NC, NR))

# partition mod 2^EMAX
seen = {}
for R in rows:
    e, r = R['e'], R['r']
    for k in range(2 ** (EMAX - e)):
        res = (r + 2 ** e * k) % M
        assert res not in seen, ('overlap', res)
        seen[res] = ('row', e, r)
for r in residual:
    assert r % M not in seen
    seen[r % M] = ('res', r)
assert len(seen) == M
wsum = sum(2 ** (EMAX - R['e']) for R in rows)
print('partition: %d accepted residues + %d residual = %d, disjoint, covers Z/%d' % (wsum, len(residual), len(seen), M))

# where do the named classes fall
def where(res, mod):
    lst = [seen[a] for a in range(M) if a % mod == res % mod]
    acc = sum(1 for z in lst if z[0] == 'row')
    return '%d mod %d: %d/%d residues accepted' % (res, mod, acc, len(lst))
for res, mod in ((14, 16), (30, 32), (23, 32), (164, 2048), (1188, 2048)):
    print(where(res, mod))

# negative controls: perturbed rows must fail on concrete t
def mutants(R):
    out = []
    if R['kind'] != 'eq':
        for dc in (1, -1, 2):
            S = dict(R); S['Y'] = [R['Y'][0] + dc, R['Y'][1]]; out.append(('Yc%+d' % dc, S))
        S = dict(R); S['Y'] = [R['Y'][0], R['Y'][1] * 2]; out.append(('Ys*2', S))
        S = dict(R); S['orient'] = 'swap' if R['orient'] == 'xy' else 'xy'; out.append(('flip', S))
        if R['j'] + 1 < R['e']:
            S = dict(R); S['j'] = R['j'] + 1; out.append(('j+1', S))
        if R['j'] > 0:
            S = dict(R); S['j'] = R['j'] - 1; out.append(('j-1', S))
    S = dict(R); S['r'] = R['r'] + 1; out.append(('r+1', S))
    if R['e'] > 1:
        S = dict(R); S['r'] = (R['r'] + 2 ** (R['e'] - 1) - 1) % 2 ** R['e'] + 1; out.append(('sibling', S))
    return out

tally, survivors = {}, []
for R in rows:
    for name, S in mutants(R):
        ok = all(check(S, t) for t in list(range(12)) + [rng.getrandbits(200) for _ in range(4)])
        tally.setdefault(name, [0, 0])
        tally[name][0] += 1
        if ok:
            tally[name][1] += 1
            survivors.append((name, S['e'], S['r']))
print('negative controls (mutant kind: tried, survived):', tally)
print('survivors (should be genuine other rules, not errors):', survivors[:10])
print('PART B VERIFY OK')
