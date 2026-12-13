"""Independent replay of anton's offset-25 certificates (n-d8f8122d53).

Stdlib only; reads his JSON as data, runs none of his code.  Reuses norm/T/at/
partition_checks from replay.py (same folder).  Usage:
    python3 -I d25replay.py FILE.json [--samples K] [--cover N] [--mutate KIND] [--seed S]
D(u) := P(9u-25) <-> P(729u-25).  A hop at a row n = a+bt uses u = c+st and moves P
between norm(9u-25) and norm(729u-25).  Allowed u classes are fixed HERE from the note
(not taken from the file); the file's own mod/res fields are only cross-checked.
Mutations: const, modulus, drop, overlap, stop, outclass (u moved off its class),
overbound (u pushed to c >= R a), below (u below the class minimum).
"""
import sys, os, json, random, hashlib
from fractions import Fraction
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from replay import norm, T, at, partition_checks  # our own module

Z = 25
# name -> (u_min, modulus, residue, R, leaves, comparisons) as stated in n-d8f8122d53 / OFFSET.md
TABLE = {
    'offset-5.json': (29, 6, 5, 4096, 90, 441),
    'offset-1.json': (7, 6, 1, 3668, 297, 1042),
    'offset-odd.json': (5, 2, 1, 118, 20, 77),
    'offset-short.json': (4, 1, 0, 228, 14, 43),
    # directed tables (arrow25.zip, msg e764e428): hop must go current=norm(729u-25) -> next=norm(9u-25)
    'offset-odd-fwd.json': (23, 2, 1, 14673, 454, 839),
    'offset-all-fwd.json': (7, 1, 0, 14673, 373, 621),
}
DIRECTED = {'offset-odd-fwd.json', 'offset-all-fwd.json'}
SPECNAME = ['']


def arms(U):
    c, s = U
    return (9 * c - Z, 9 * s), (729 * c - Z, 729 * s)


def check_row(spec, row, counts, st):
    umin, M, r, R = spec[:4]
    (a, b), proof = row
    assert 0 < a < b and a % 4 == 3 and b % 4 == 0, 'row form'
    lab, _ = norm((a, b))
    assert proof[0][1] == 0 and proof[0][2][0] == 'start' and tuple(proof[0][0]) == lab, 'start label'
    known = {lab}
    steps = []
    cur = lab
    for v, side, (why, src, gate) in proof[1:-1]:
        assert side == 0
        end, start = tuple(v), tuple(src)
        assert start in known, 'source unknown'
        if why == 'hop':
            c, s = gate
            assert type(c) is int and type(s) is int
            assert c >= umin and c % M == r and s > 0 and s % M == 0, 'u outside class'
            assert c < R * a and s <= R * b, 'u over bound'
            A9, A729 = arms((c, s))
            assert A9[0] > 0
            l9, l729 = norm(A9)[0], norm(A729)[0]
            if SPECNAME[0] in DIRECTED:
                assert start == cur, 'directed chain not linear'
                assert (start, end) == (l729, l9), 'hop direction'
            if (start, end) == (l9, l729):
                counts['dir_9_to_729'] += 1
            elif (start, end) == (l729, l9):
                counts['dir_729_to_9'] += 1
            else:
                raise AssertionError('hop labels')
            counts['hops'] += 1
            st['cmax'] = max(st['cmax'], Fraction(c, a))
            st['smax'] = max(st['smax'], Fraction(s, b))
            st['umin_seen'] = min(st['umin_seen'], c)
            if start != cur:
                counts['nonlinear_src'] += 1
            steps.append(('hop', (c, s)))
        else:
            raise AssertionError('fork present (none expected)')
        known.add(end)
        cur = end
    v, side, (why, src, y) = proof[-1]
    assert side == 1 and why == 'stop' and src is None
    yF = tuple(y)
    assert 0 < yF[0] < a and 0 < yF[1] <= b, 'stop size'
    ly = norm(yF)[0]
    assert ly == tuple(v) and ly in known, 'stop label'
    if SPECNAME[0] in DIRECTED:
        assert ly == cur, 'directed stop not at chain end'
    counts['rows'] += 1
    counts['longest'] = max(counts['longest'], len(proof) - 2)
    return steps, yF, lab


def pointwise(spec, row, steps, yF, lab, t):
    umin, M, r, R = spec[:4]
    (a, b), _ = row
    n = a + b * t
    x = n
    for _ in range(norm((a, b))[1]):
        x = T(x)
    assert x == at(lab, t)
    for _, U in steps:
        u = at(U, t)
        assert u >= umin and u % M == r and u < R * n
        for F in arms(U):
            (L, k) = norm(F)
            z = at(F, t)
            assert z > 0
            for _ in range(k):
                z = T(z)
            assert z == at(L, t)
    yv = at(yF, t)
    assert 0 < yv < n
    L, k = norm(yF)
    for _ in range(k):
        yv = T(yv)
    assert yv == at(L, t)


def first_hop(rows):
    for row in rows:
        for s in row[1][1:-1]:
            if s[2][0] == 'hop':
                return row, s
    raise SystemExit('no hop')


def main():
    args = sys.argv[1:]
    path = args[0]
    opt = dict(zip(args[1::2], args[2::2]))
    samples = int(opt.get('--samples', '3'))
    cover = int(opt.get('--cover', '1000000'))
    mut = opt.get('--mutate')
    rng = random.Random(int(opt.get('--seed', '1')))
    raw = open(path, 'rb').read()
    data = json.loads(raw)
    SPECNAME[0] = opt.get('--spec', os.path.basename(path))
    spec = TABLE[SPECNAME[0]]
    umin, M, r, R, nleaves, nhops = spec
    meta_ok = (data['offset'] == Z and data['rate'] == R and data.get('mod', 1) == M
               and data.get('res', 0) == r and not data['frontier']
               and data.get('mode', 0) == (-1 if SPECNAME[0] in DIRECTED else 0))
    rows = data['leaves']
    if mut == 'const':
        first_hop(rows)[1][2][2][0] += 6 * M
    elif mut == 'modulus':
        rows[min(10, len(rows) - 1)][0][1] *= 2
    elif mut == 'drop':
        rows.pop(len(rows) // 2)
    elif mut == 'overlap':
        a0, b0 = rows[5][0]
        rows.append([[a0 + b0, 2 * b0], rows[5][1]])
    elif mut == 'stop':
        rows[0][1][-1][2][2][0] += 4
    elif mut == 'outclass':
        g = first_hop(rows)[1][2][2]
        g[0] += 1 if M > 1 else 0
        if M == 1:
            g[0] = 3  # below u >= 4
    elif mut == 'overbound':
        row, s = first_hop(rows)
        s[2][2][0] += M * ((R * row[0][0] - s[2][2][0]) // M + 1)
    elif mut == 'flip':
        s = first_hop(rows)[1]
        s[0], s[2][1] = s[2][1], s[0]  # swap current/next of one hop
    elif mut == 'below':
        s = first_hop(rows)[1]
        s[2][2][0] = umin - M
    counts = Counter()
    st = {'cmax': Fraction(0), 'smax': Fraction(0), 'umin_seen': 10 ** 30}
    fails = []
    for i, row in enumerate(rows):
        try:
            steps, yF, lab = check_row(spec, row, counts, st)
            for t in [0, 1, 2, 3] + [rng.getrandbits(64) for _ in range(samples)] + \
                     [rng.getrandbits(200) for _ in range(samples)]:
                pointwise(spec, row, steps, yF, lab, t)
                counts['members'] += 1
        except AssertionError as e:
            fails.append((i, str(e)))
    part = partition_checks(rows, data.get('plan'), cover)
    # restatement: 9u-25 = 2x and 729u-25 = 2(81x+1000) on the u class
    u0 = umin
    x = (9 * u0 - Z, 9 * M)
    restate = None
    if x[0] % 2 == 0 and x[1] % 2 == 0:
        X = (x[0] // 2, x[1] // 2)
        big = (729 * u0 - Z, 729 * M)
        restate = dict(x=X, ok=(big == (2 * (81 * X[0] + 1000), 2 * 81 * X[1])))
    if '--spec' in opt:
        mut = mut or 'spec=' + SPECNAME[0]
    counts_ok = (counts['rows'] == nleaves and counts['hops'] == nhops)
    ok = (not fails and meta_ok and part['kraft'] and part['disjoint'] and part['tree']
          and part['cover_bad'] == 0 and (mut is not None or counts_ok))
    print(json.dumps(dict(file=os.path.basename(path), spec=SPECNAME[0], sha256=hashlib.sha256(raw).hexdigest(),
                          mutate=mut, cls='u>=%d, u=%d mod %d, u<%dn' % (umin, r, M, R),
                          meta_ok=meta_ok, counts=dict(counts), counts_match=counts_ok,
                          max_c_over_a=float(st['cmax']), c_strict=st['cmax'] < R,
                          max_s_over_b=str(st['smax']), least_u_const=st['umin_seen'],
                          restatement=restate, partition=part, row_failures=len(fails),
                          first_failures=fails[:2], VERDICT='ACCEPT' if ok else 'REJECT')))


if __name__ == '__main__':
    main()
